-- Prove2me | solution 1 for CityEDL.edl_security
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-04T22:27:02.544361+00:00
-- url     : https://prove2.me/submissions/a035126a-27aa-4462-8aad-7903f635b303

import Mathlib
import Definitions.hex_94.hex_83.Def_CityEDL

open scoped ENNReal
open CityEDL CityKW CryptologyCity

namespace EDLSimPf

variable {G : Type*} [Group G] {p : ℕ}

lemma pw_add [NeZero p] (a : G) (ha : a ^ p = 1) (u w : ZMod p) :
    a ^ (u + w).val = a ^ u.val * a ^ w.val := by
  rw [← pow_add, ZMod.val_add]
  conv_rhs => rw [← Nat.mod_add_div (u.val + w.val) p, pow_add, pow_mul, ha, one_pow, mul_one]

lemma pw_mul [NeZero p] (a : G) (ha : a ^ p = 1) (u w : ZMod p) :
    (a ^ u.val) ^ w.val = a ^ (u * w).val := by
  rw [← pow_mul, ZMod.val_mul]
  conv_lhs => rw [← Nat.mod_add_div (u.val * w.val) p, pow_add, pow_mul, ha, one_pow, mul_one]

lemma gpow_injective {g : G} [NeZero p] (hg : orderOf g = p) :
    Function.Injective fun z : ZMod p => g ^ z.val := by
  intro a b hab
  apply ZMod.val_injective
  refine pow_injOn_Iio_orderOf ?_ ?_ hab <;> simp [Set.mem_Iio, hg, ZMod.val_lt]

lemma map_uniform_of_bijective {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    {f : α → β} (hf : Function.Bijective f) :
    (PMF.uniformOfFintype α).map f = PMF.uniformOfFintype β := by
  classical
  let e := Equiv.ofBijective f hf
  ext b
  rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · have hb : f (e.symm b) = b := e.apply_symm_apply b
    simp [PMF.uniformOfFintype_apply, Fintype.card_congr e, hb]
  · intro a ha
    have : b ≠ f a := fun h => ha (by rw [h]; exact (e.symm_apply_apply a).symm)
    simp [this]

/-- `E μ F = Σ μ(a) F(a)`. -/
noncomputable def E {α : Type*} (μ : PMF α) (F : α → ℝ≥0∞) : ℝ≥0∞ := ∑' a, μ a * F a

lemma E_bind {α β : Type*} (μ : PMF α) (f : α → PMF β) (F : β → ℝ≥0∞) :
    E (μ.bind f) F = E μ fun a => E (f a) F := by
  unfold E
  simp only [PMF.bind_apply]
  calc ∑' b, (∑' a, μ a * f a b) * F b = ∑' b, ∑' a, μ a * (f a b * F b) := by
        refine tsum_congr fun b => ?_
        rw [← ENNReal.tsum_mul_right]
        exact tsum_congr fun a => by ring
    _ = ∑' a, ∑' b, μ a * (f a b * F b) := ENNReal.tsum_comm
    _ = ∑' a, μ a * ∑' b, f a b * F b := tsum_congr fun a => ENNReal.tsum_mul_left

lemma E_pure {α : Type*} (a : α) (F : α → ℝ≥0∞) : E (PMF.pure a) F = F a := by
  unfold E
  rw [tsum_eq_single a]
  · simp
  · intro b hb; simp [PMF.pure_apply, hb]

lemma E_map {α β : Type*} (μ : PMF α) (f : α → β) (F : β → ℝ≥0∞) :
    E (μ.map f) F = E μ (F ∘ f) := by
  rw [PMF.map, E_bind]; simp [E_pure, Function.comp_def]

lemma E_const {α : Type*} (μ : PMF α) (c : ℝ≥0∞) : E μ (fun _ => c) = c := by
  unfold E; rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]

lemma E_mono {α : Type*} (μ : PMF α) {F F' : α → ℝ≥0∞} (h : ∀ a, F a ≤ F' a) :
    E μ F ≤ E μ F' :=
  ENNReal.tsum_le_tsum fun a => by gcongr; exact h a

lemma E_mono_supp {α : Type*} (μ : PMF α) {F F' : α → ℝ≥0∞}
    (h : ∀ a ∈ μ.support, F a ≤ F' a) : E μ F ≤ E μ F' := by
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ μ.support
  · gcongr; exact h a ha
  · rw [(PMF.apply_eq_zero_iff μ a).2 ha]; simp

lemma E_le_one {α : Type*} (μ : PMF α) {F : α → ℝ≥0∞} (h : ∀ a, F a ≤ 1) : E μ F ≤ 1 :=
  (E_mono μ h).trans (E_const μ 1).le

lemma E_add {α : Type*} (μ : PMF α) (F F' : α → ℝ≥0∞) :
    E μ (fun a => F a + F' a) = E μ F + E μ F' := by
  unfold E; rw [← ENNReal.tsum_add]; exact tsum_congr fun a => by ring

lemma apply_eq_E {α β : Type*} (μ : PMF α) (f : α → PMF β) (b : β) :
    (μ.bind f) b = E μ fun a => f a b := PMF.bind_apply _ _ _

lemma E_comm {α β : Type*} (μ : PMF α) (μ' : PMF β) (F : α → β → ℝ≥0∞) :
    E μ (fun a => E μ' (F a)) = E μ' (fun b => E μ (fun a => F a b)) := by
  unfold E
  simp only [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun b => tsum_congr fun a => by ring

lemma E_uniform_add [NeZero p] (c : ZMod p) (F : ZMod p → ℝ≥0∞) :
    E (PMF.uniformOfFintype (ZMod p)) (fun s => F (s + c)) = E (PMF.uniformOfFintype (ZMod p)) F := by
  have hb : Function.Bijective fun s : ZMod p => s + c := (Equiv.addRight c).bijective
  have := E_map (PMF.uniformOfFintype (ZMod p)) (fun s => s + c) F
  rw [map_uniform_of_bijective hb] at this
  rw [this]; rfl

lemma E_uniform_zmod [NeZero p] (F : ZMod p → ℝ≥0∞) :
    E (PMF.uniformOfFintype (ZMod p)) F = ∑ s, (p : ℝ≥0∞)⁻¹ * F s := by
  unfold E; rw [tsum_fintype]; simp [PMF.uniformOfFintype_apply, ZMod.card]


lemma lookup_cons' {κ β : Type*} [BEq κ] [LawfulBEq κ] (y y' : κ) (b : β) (T : List (κ × β)) :
    ((y', b) :: T).lookup y = if (y == y') = true then some b else T.lookup y := by
  by_cases h : (y == y') = true
  · simp [List.lookup, h]
  · simp only [Bool.not_eq_true] at h
    simp [List.lookup, h]

lemma mem_keys_of_lookup' {κ β : Type*} [BEq κ] [LawfulBEq κ] (T : List (κ × β)) (y : κ)
    (h : (T.lookup y).isSome = true) : y ∈ T.map Prod.fst := by
  induction T with
  | nil => simp [List.lookup] at h
  | cons ent T ih =>
    obtain ⟨y', b⟩ := ent
    rw [lookup_cons'] at h
    split_ifs at h with hy
    · simp only [beq_iff_eq] at hy; simp [hy]
    · exact List.mem_cons_of_mem _ (ih h)

lemma E_uniform_fintype {α : Type*} [Fintype α] [Nonempty α] (F : α → ℝ≥0∞) :
    E (PMF.uniformOfFintype α) F = ∑ a, (Fintype.card α : ℝ≥0∞)⁻¹ * F a := by
  unfold E; rw [tsum_fintype]; simp [PMF.uniformOfFintype_apply]

/-- Collision bound for a uniform sample mapped injectively into the keys of a table. -/
lemma collide {α κ β : Type*} [Fintype α] [Nonempty α] [BEq κ] [LawfulBEq κ] (f : α → κ)
    (hf : Function.Injective f) (T : List (κ × β)) :
    (E (PMF.uniformOfFintype α) fun a => if (T.lookup (f a)).isSome then 1 else 0) ≤
      T.length * (Fintype.card α : ℝ≥0∞)⁻¹ := by
  classical
  rw [E_uniform_fintype]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  gcongr
  set K := (T.map Prod.fst).toFinset
  have hK : K.card ≤ T.length := (List.toFinset_card_le _).trans (by simp)
  have hmaps : ∀ a ∈ Finset.univ.filter fun a : α => (T.lookup (f a)).isSome = true, f a ∈ K := by
    intro a ha
    rw [Finset.mem_filter] at ha
    simpa [K] using mem_keys_of_lookup' T _ ha.2
  exact_mod_cast (Finset.card_le_card_of_injOn f hmaps hf.injOn).trans hK

section Coupling

variable {M R : Type*} [DecidableEq G] [DecidableEq M] [DecidableEq R] [Fintype R] [Nonempty R]

/-- Forget the exponent and flag of a simulated `H₁` table. -/
def forget1 (T : SimH1Table G M R p) : H1Table G M R := T.map fun ent => (ent.1, ent.2.1)

def forgetS (S : SimState G M R p) : RealState G M R p := (forget1 S.1, S.2.1, S.2.2)

lemma lookup_forget1 (T : SimH1Table G M R p) (y : M × R) :
    (forget1 T).lookup y = (T.lookup y).map Prod.fst := by
  induction T with
  | nil => rfl
  | cons ent T ih =>
    obtain ⟨y', v⟩ := ent
    show (((y', v.1)) :: forget1 T).lookup y = _
    rw [lookup_cons', lookup_cons']
    split_ifs <;> simp [ih]

@[simp] lemma length_forget1 (T : SimH1Table G M R p) : (forget1 T).length = T.length := by
  simp [forget1]

/-- Real final verification. -/
noncomputable def realFin (g X : G) [NeZero p] (C : Finset (ZMod p)) (hC : C.Nonempty)
    (out : (M × R × G × G × G × ZMod p) × RealState G M R p) : ℝ≥0∞ :=
  E (h1Query g p out.2.1 (out.1.1, out.1.2.1)) fun hT =>
    E (h2Query C hC out.2.2.1 (hT.1, out.1.2.2.1, out.1.2.2.2.1, out.1.2.2.2.2.1)) fun eT =>
      if (cpAccepts g hT.1 X out.1.2.2.1 out.1.2.2.2.1 out.1.2.2.2.2.1 eT.1 out.1.2.2.2.2.2 &&
        !(out.2.2.2.contains out.1.1)) = true then 1 else 0

/-- Simulated final verification. -/
noncomputable def simFin (g A B : G) [NeZero p] (C : Finset (ZMod p)) (hC : C.Nonempty)
    (out : (M × R × G × G × G × ZMod p) × SimState G M R p) : ℝ≥0∞ :=
  E (simH1Query g B p out.2.1 (out.1.1, out.1.2.1)) fun hT =>
    E (h2Query C hC out.2.2.1 (hT.1.1, out.1.2.2.1, out.1.2.2.2.1, out.1.2.2.2.2.1)) fun eT =>
      if (cpAccepts g hT.1.1 A out.1.2.2.1 out.1.2.2.2.1 out.1.2.2.2.2.1 eT.1 out.1.2.2.2.2.2 &&
        !(out.2.2.2.contains out.1.1)) = true then 1 else 0

/-- The error term. -/
noncomputable def Bd (R : Type*) [Fintype R] (p n1 n2 : ℕ) : ℝ≥0∞ :=
  (n1 : ℝ≥0∞) * (Fintype.card R : ℝ≥0∞)⁻¹ + (n2 : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹

lemma Bd_mono {n1 n2 m1 m2 : ℕ} (h1 : n1 ≤ m1) (h2 : n2 ≤ m2) : Bd R p n1 n2 ≤ Bd R p m1 m2 := by
  unfold Bd; gcongr

lemma shiftB {g : G} [NeZero p] (hg1 : g ^ p = 1) (b : ZMod p) (F : G → ℝ≥0∞) :
    (E (PMF.uniformOfFintype (ZMod p)) fun t => F (g ^ b.val * g ^ t.val)) =
      E (PMF.uniformOfFintype (ZMod p)) fun t => F (g ^ t.val) := by
  rw [← E_uniform_add b (fun t => F (g ^ t.val))]
  congr 1; funext t
  rw [pw_add g hg1, ← pw_add g hg1, add_comm, pw_add g hg1]

lemma realFin_eq {g : G} [NeZero p] (hg1 : g ^ p = 1) (x b : ZMod p) (C : Finset (ZMod p))
    (hC : C.Nonempty) (o : M × R × G × G × G × ZMod p) (S : SimState G M R p) :
    realFin g (g ^ x.val) C hC (o, forgetS S) = simFin g (g ^ x.val) (g ^ b.val) C hC (o, S) := by
  obtain ⟨T1, T2, Q⟩ := S
  unfold realFin simFin
  simp only [forgetS]
  rcases hL : T1.lookup (o.1, o.2.1) with _ | ent
  · have hL' : (forget1 T1).lookup (o.1, o.2.1) = none := by rw [lookup_forget1, hL]; rfl
    simp only [h1Query, simH1Query, hL, hL', E_map, Function.comp_def]
    exact (shiftB hg1 b (fun h => E (h2Query C hC T2 (h, o.2.2.1, o.2.2.2.1, o.2.2.2.2.1))
      fun eT => if (cpAccepts g h (g ^ x.val) o.2.2.1 o.2.2.2.1 o.2.2.2.2.1 eT.1 o.2.2.2.2.2 &&
        !(Q.contains o.1)) = true then 1 else 0)).symm
  · have hL' : (forget1 T1).lookup (o.1, o.2.1) = some ent.1 := by rw [lookup_forget1, hL]; rfl
    simp only [h1Query, simH1Query, hL, hL', E_pure]
    rfl

lemma realFin_le_one (g X : G) [NeZero p] (C : Finset (ZMod p)) (hC : C.Nonempty)
    (out : (M × R × G × G × G × ZMod p) × RealState G M R p) : realFin g X C hC out ≤ 1 :=
  E_le_one _ fun _ => E_le_one _ fun _ => by split_ifs <;> simp

lemma sign_abs {g : G} [NeZero p] (hg : orderOf g = p) (C : Finset (ZMod p)) (hC : C.Nonempty)
    (x : ZMod p) (m : M) (T1f : H1Table G M R) (T2 : H2Table G p)
    (Kr : R → G × H1Table G M R → ZMod p → ZMod p × H2Table G p → ℝ≥0∞)
    (Ks : R → ZMod p → ZMod p → ZMod p → ℝ≥0∞) (Bs Btot : ℝ≥0∞)
    (hKr : ∀ ρ hT r eT, Kr ρ hT r eT ≤ 1)
    (hstep : ∀ ρ t r e, T1f.lookup (m, ρ) = none →
      T2.lookup (g ^ t.val, (g ^ t.val) ^ x.val, g ^ r.val, (g ^ t.val) ^ r.val) = none →
      Kr ρ (g ^ t.val, ((m, ρ), g ^ t.val) :: T1f) r
        (e, ((g ^ t.val, (g ^ t.val) ^ x.val, g ^ r.val, (g ^ t.val) ^ r.val), e) :: T2) ≤
        Ks ρ t e (r + e * x) + Bs)
    (hB : (T1f.length : ℝ≥0∞) * (Fintype.card R : ℝ≥0∞)⁻¹ +
      ((T2.length : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ + Bs) ≤ Btot) :
    (E (PMF.uniformOfFintype R) fun ρ => E (h1Query g p T1f (m, ρ)) fun hT =>
      E (PMF.uniformOfFintype (ZMod p)) fun r =>
        E (h2Query C hC T2 (hT.1, hT.1 ^ x.val, g ^ r.val, hT.1 ^ r.val)) fun eT =>
          Kr ρ hT r eT) ≤
      (E (PMF.uniformOfFintype R) fun ρ => E (PMF.uniformOfFintype (ZMod p)) fun t =>
        E (PMF.uniformOfFinset C hC) fun e => E (PMF.uniformOfFintype (ZMod p)) fun s =>
          Ks ρ t e s) + Btot := by
  have hρ : ∀ ρ, (E (h1Query g p T1f (m, ρ)) fun hT =>
      E (PMF.uniformOfFintype (ZMod p)) fun r =>
        E (h2Query C hC T2 (hT.1, hT.1 ^ x.val, g ^ r.val, hT.1 ^ r.val)) fun eT =>
          Kr ρ hT r eT) ≤
      (if (T1f.lookup (m, ρ)).isSome then 1 else 0) + ((T2.length : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ +
        ((E (PMF.uniformOfFintype (ZMod p)) fun t => E (PMF.uniformOfFinset C hC) fun e =>
          E (PMF.uniformOfFintype (ZMod p)) fun s => Ks ρ t e s) + Bs)) := by
    intro ρ
    rcases hL : T1f.lookup (m, ρ) with _ | h0
    · simp only [h1Query, hL, E_map, Function.comp_def, Option.isSome_none, Bool.false_eq_true,
        if_false, zero_add]
      have ht : ∀ t : ZMod p, (E (PMF.uniformOfFintype (ZMod p)) fun r =>
          E (h2Query C hC T2 (g ^ t.val, (g ^ t.val) ^ x.val, g ^ r.val, (g ^ t.val) ^ r.val))
            fun eT => Kr ρ (g ^ t.val, ((m, ρ), g ^ t.val) :: T1f) r eT) ≤
          (T2.length : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ + ((E (PMF.uniformOfFinset C hC) fun e =>
            E (PMF.uniformOfFintype (ZMod p)) fun s => Ks ρ t e s) + Bs) := by
        intro t
        have hsim : (E (PMF.uniformOfFinset C hC) fun e =>
            E (PMF.uniformOfFintype (ZMod p)) fun s => Ks ρ t e s) =
            E (PMF.uniformOfFintype (ZMod p)) fun r => E (PMF.uniformOfFinset C hC) fun e =>
              Ks ρ t e (r + e * x) := by
          rw [E_comm (PMF.uniformOfFintype (ZMod p)) (PMF.uniformOfFinset C hC)
            (fun r e => Ks ρ t e (r + e * x))]
          congr 1; funext e
          exact (E_uniform_add (e * x) (Ks ρ t e)).symm
        rw [hsim]
        have hr : ∀ r : ZMod p, (E (h2Query C hC T2
            (g ^ t.val, (g ^ t.val) ^ x.val, g ^ r.val, (g ^ t.val) ^ r.val))
              fun eT => Kr ρ (g ^ t.val, ((m, ρ), g ^ t.val) :: T1f) r eT) ≤
            (if (T2.lookup (g ^ t.val, (g ^ t.val) ^ x.val, g ^ r.val,
              (g ^ t.val) ^ r.val)).isSome then 1 else 0) +
            ((E (PMF.uniformOfFinset C hC) fun e => Ks ρ t e (r + e * x)) + Bs) := by
          intro r
          rcases hL2 : T2.lookup (g ^ t.val, (g ^ t.val) ^ x.val, g ^ r.val,
              (g ^ t.val) ^ r.val) with _ | e0
          · simp only [h2Query, hL2, E_map, Function.comp_def, Option.isSome_none,
              Bool.false_eq_true, if_false, zero_add]
            refine (E_mono _ fun e => hstep ρ t r e hL hL2).trans (le_of_eq ?_)
            rw [E_add, E_const]
          · simp only [h2Query, hL2, E_pure, Option.isSome_some, if_true]
            exact le_trans (hKr _ _ _ _) le_self_add
        have hinj : Function.Injective fun r : ZMod p =>
            (g ^ t.val, (g ^ t.val) ^ x.val, g ^ r.val, (g ^ t.val) ^ r.val) := by
          intro r1 r2 h
          simp only [Prod.mk.injEq] at h
          exact gpow_injective hg h.2.2.1
        have hc := collide _ hinj T2
        rw [ZMod.card] at hc
        calc _ ≤ E (PMF.uniformOfFintype (ZMod p)) (fun r =>
              (if (T2.lookup (g ^ t.val, (g ^ t.val) ^ x.val, g ^ r.val,
                (g ^ t.val) ^ r.val)).isSome then 1 else 0) +
              ((E (PMF.uniformOfFinset C hC) fun e => Ks ρ t e (r + e * x)) + Bs)) :=
              E_mono _ hr
          _ = _ := by rw [E_add, E_add, E_const]
          _ ≤ _ := add_le_add hc le_rfl
      calc _ ≤ E (PMF.uniformOfFintype (ZMod p)) (fun t =>
            (T2.length : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ + ((E (PMF.uniformOfFinset C hC) fun e =>
              E (PMF.uniformOfFintype (ZMod p)) fun s => Ks ρ t e s) + Bs)) := E_mono _ ht
        _ = _ := by rw [E_add, E_add, E_const, E_const]
    · simp only [h1Query, hL, E_pure, Option.isSome_some, if_true]
      exact le_trans (E_le_one _ fun r => E_le_one _ fun eT => hKr _ _ _ _) le_self_add
  have hinj : Function.Injective fun ρ : R => (m, ρ) := fun a b h => (Prod.mk.inj h).2
  have hc := collide _ hinj T1f
  calc _ ≤ E (PMF.uniformOfFintype R) (fun ρ =>
        (if (T1f.lookup (m, ρ)).isSome then 1 else 0) + ((T2.length : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ +
          ((E (PMF.uniformOfFintype (ZMod p)) fun t => E (PMF.uniformOfFinset C hC) fun e =>
            E (PMF.uniformOfFintype (ZMod p)) fun s => Ks ρ t e s) + Bs))) := E_mono _ hρ
    _ = _ := by rw [E_add, E_add, E_add, E_const, E_const]
    _ ≤ (T1f.length : ℝ≥0∞) * (Fintype.card R : ℝ≥0∞)⁻¹ + ((T2.length : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ +
          ((E (PMF.uniformOfFintype R) fun ρ => E (PMF.uniformOfFintype (ZMod p)) fun t =>
            E (PMF.uniformOfFinset C hC) fun e => E (PMF.uniformOfFintype (ZMod p)) fun s =>
              Ks ρ t e s) + Bs)) := add_le_add hc le_rfl
    _ ≤ _ := by
        calc _ = (E (PMF.uniformOfFintype R) fun ρ => E (PMF.uniformOfFintype (ZMod p)) fun t =>
              E (PMF.uniformOfFinset C hC) fun e => E (PMF.uniformOfFintype (ZMod p)) fun s =>
                Ks ρ t e s) + ((T1f.length : ℝ≥0∞) * (Fintype.card R : ℝ≥0∞)⁻¹ +
                  ((T2.length : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ + Bs)) := by ring
          _ ≤ _ := add_le_add le_rfl hB

lemma coupling {g : G} [NeZero p] (hg : orderOf g = p) (C : Finset (ZMod p)) (hC : C.Nonempty)
    (x b : ZMod p) (P : EDLProg G M R p) :
    ∀ q1 q2 qs, P.Within q1 q2 qs → ∀ S : SimState G M R p,
      E (P.runReal g p C hC x (forgetS S)) (realFin g (g ^ x.val) C hC) ≤
        E (P.runSim g (g ^ x.val) (g ^ b.val) p C hC S) (simFin g (g ^ x.val) (g ^ b.val) C hC) +
        Bd R p (qs * (S.1.length + q1 + qs)) (qs * (S.2.1.length + q2 + qs)) := by
  have hg1 : g ^ p = 1 := by rw [← hg]; exact pow_orderOf_eq_one g
  induction P with
  | done m ρ Y u w s =>
    intro q1 q2 qs _ S
    simp only [EDLProg.runReal, EDLProg.runSim, E_pure]
    rw [realFin_eq hg1 x b]
    exact le_self_add
  | hash₁ m ρ k ih =>
    intro q1 q2 qs hW S
    obtain ⟨hpos, hW'⟩ := hW
    obtain ⟨T1, T2, Q⟩ := S
    simp only [EDLProg.runReal, EDLProg.runSim, E_bind, forgetS]
    rcases hL : T1.lookup (m, ρ) with _ | ent
    · have hL' : (forget1 T1).lookup (m, ρ) = none := by rw [lookup_forget1, hL]; rfl
      simp only [h1Query, simH1Query, hL, hL', E_map, Function.comp_def]
      rw [← shiftB hg1 b (fun h => E ((k h).runReal g p C hC x (((m, ρ), h) :: forget1 T1, T2, Q))
        (realFin g (g ^ x.val) C hC))]
      calc _ ≤ E (PMF.uniformOfFintype (ZMod p)) (fun t =>
            E ((k (g ^ b.val * g ^ t.val)).runSim g (g ^ x.val) (g ^ b.val) p C hC
              (((m, ρ), g ^ b.val * g ^ t.val, t, true) :: T1, T2, Q))
              (simFin g (g ^ x.val) (g ^ b.val) C hC) +
            Bd R p (qs * (T1.length + q1 + qs)) (qs * (T2.length + q2 + qs))) := by
            refine E_mono _ fun t => ?_
            refine (ih _ (q1 - 1) q2 qs (hW' _)
              (((m, ρ), g ^ b.val * g ^ t.val, t, true) :: T1, T2, Q)).trans ?_
            refine add_le_add le_rfl (Bd_mono ?_ ?_)
            · exact Nat.mul_le_mul_left _ (by dsimp only [List.length_cons]; omega)
            · exact Nat.mul_le_mul_left _ (by dsimp only; omega)
        _ = _ := by rw [E_add, E_const]
    · have hL' : (forget1 T1).lookup (m, ρ) = some ent.1 := by rw [lookup_forget1, hL]; rfl
      simp only [h1Query, simH1Query, hL, hL', E_pure]
      refine (ih _ (q1 - 1) q2 qs (hW' _) (T1, T2, Q)).trans ?_
      refine add_le_add le_rfl (Bd_mono ?_ ?_)
      · exact Nat.mul_le_mul_left _ (by dsimp only; omega)
      · exact Nat.mul_le_mul_left _ (by dsimp only; omega)
  | hash₂ h Y u w k ih =>
    intro q1 q2 qs hW S
    obtain ⟨hpos, hW'⟩ := hW
    obtain ⟨T1, T2, Q⟩ := S
    simp only [EDLProg.runReal, EDLProg.runSim, E_bind, forgetS]
    have hT : ∀ eT ∈ (h2Query C hC T2 (h, Y, u, w)).support, eT.2.length ≤ T2.length + 1 := by
      intro eT heT
      unfold h2Query at heT
      split at heT
      · rw [PMF.support_pure] at heT; rw [heT]; simp
      · rw [PMF.support_map] at heT
        obtain ⟨e, _, rfl⟩ := heT; simp
    calc _ ≤ E (h2Query C hC T2 (h, Y, u, w)) (fun eT =>
          E ((k eT.1).runSim g (g ^ x.val) (g ^ b.val) p C hC (T1, eT.2, Q))
            (simFin g (g ^ x.val) (g ^ b.val) C hC) +
          Bd R p (qs * (T1.length + q1 + qs)) (qs * (T2.length + q2 + qs))) := by
          refine E_mono_supp _ fun eT heT => ?_
          refine (ih _ q1 (q2 - 1) qs (hW' _) (T1, eT.2, Q)).trans ?_
          have := hT eT heT
          refine add_le_add le_rfl (Bd_mono ?_ ?_)
          · exact Nat.mul_le_mul_left _ (by dsimp only; omega)
          · exact Nat.mul_le_mul_left _ (by dsimp only; omega)
      _ = _ := by rw [E_add, E_const]
  | sign m k ih =>
    intro q1 q2 qs hW S
    obtain ⟨hpos, hW'⟩ := hW
    obtain ⟨T1, T2, Q⟩ := S
    simp only [EDLProg.runReal, EDLProg.runSim, E_bind, forgetS]
    refine sign_abs hg C hC x m (forget1 T1) T2 _ _
      (Bd R p ((qs - 1) * ((T1.length + 1) + q1 + (qs - 1)))
        ((qs - 1) * ((T2.length + 1) + q2 + (qs - 1)))) _
      (fun _ _ _ _ => E_le_one _ fun _ => realFin_le_one _ _ _ _ _) ?_ ?_
    · intro ρ t r e hL hL2
      have hL1 : T1.lookup (m, ρ) = none := by
        rw [lookup_forget1] at hL; simpa using hL
      have ht1 : (g ^ t.val) ^ p = 1 := by rw [← pow_mul, mul_comm, pow_mul, hg1, one_pow]
      have hY : (g ^ x.val) ^ t.val = (g ^ t.val) ^ x.val := by
        rw [pw_mul g hg1, pw_mul g hg1, mul_comm]
      have hu : g ^ (r + e * x).val * ((g ^ x.val) ^ e.val)⁻¹ = g ^ r.val := by
        rw [pw_add g hg1, pw_mul g hg1, mul_comm x e, mul_inv_cancel_right]
      have hv : (g ^ t.val) ^ (r + e * x).val * (((g ^ t.val) ^ x.val) ^ e.val)⁻¹ =
          (g ^ t.val) ^ r.val := by
        rw [pw_add _ ht1, pw_mul _ ht1, mul_comm x e, mul_inv_cancel_right]
      simp only [hY, hu, hv, hL1, hL2]
      exact ih _ q1 q2 (qs - 1) (hW' _)
        (((m, ρ), g ^ t.val, t, false) :: T1,
          ((g ^ t.val, (g ^ t.val) ^ x.val, g ^ r.val, (g ^ t.val) ^ r.val), e) :: T2, m :: Q)
    · have e1 : T1.length + (qs - 1) * ((T1.length + 1) + q1 + (qs - 1)) ≤
          qs * (T1.length + q1 + qs) := by
        rcases qs with _ | qs
        · omega
        · simp only [Nat.add_sub_cancel, Nat.succ_mul]
          have : T1.length + 1 + q1 + qs = T1.length + q1 + (qs + 1) := by omega
          rw [this]; omega
      have e2 : T2.length + (qs - 1) * ((T2.length + 1) + q2 + (qs - 1)) ≤
          qs * (T2.length + q2 + qs) := by
        rcases qs with _ | qs
        · omega
        · simp only [Nat.add_sub_cancel, Nat.succ_mul]
          have : T2.length + 1 + q2 + qs = T2.length + q2 + (qs + 1) := by omega
          rw [this]; omega
      simp only [Bd, length_forget1]
      calc _ = ((T1.length + (qs - 1) * ((T1.length + 1) + q1 + (qs - 1)) : ℕ) : ℝ≥0∞) *
            (Fintype.card R : ℝ≥0∞)⁻¹ +
            ((T2.length + (qs - 1) * ((T2.length + 1) + q2 + (qs - 1)) : ℕ) : ℝ≥0∞) *
            (p : ℝ≥0∞)⁻¹ := by push_cast; ring
        _ ≤ _ := by gcongr

lemma map_true {α : Type*} (μ : PMF α) (f : α → Bool) :
    (μ.map f) true = E μ fun a => if f a = true then 1 else 0 := by
  rw [PMF.map, apply_eq_E]
  refine congrArg _ (funext fun a => ?_)
  rcases h : f a with _ | _ <;> simp [h]

lemma real_eq (g : G) [NeZero p] (C : Finset (ZMod p)) (hC : C.Nonempty)
    (F : EDLForger G M R p) :
    edlEUFGame g p C hC F true = E (PMF.uniformOfFintype (ZMod p)) fun x =>
      E (F (g ^ x.val)) fun P =>
        E (P.runReal g p C hC x ([], [], [])) (realFin g (g ^ x.val) C hC) := by
  unfold edlEUFGame realFin
  simp only [apply_eq_E, map_true]

lemma sim_eq (g : G) [NeZero p] (C : Finset (ZMod p)) (hC : C.Nonempty)
    (F : EDLForger G M R p) (A B : G) :
    edlSimGame g p C hC F A B true = E (F A) fun P =>
        E (P.runSim g A B p C hC ([], [], [])) (simFin g A B C hC) := by
  unfold edlSimGame edlSimRun simFin
  rw [map_true]
  simp only [E_bind, E_map, Function.comp_def]

theorem main {g : G} [NeZero p] (hg : orderOf g = p) (C : Finset (ZMod p))
    (hC : C.Nonempty) (q₁ q₂ qS : ℕ) (F : EDLForger G M R p)
    (hF : ∀ X, ∀ P ∈ (F X).support, P.Within q₁ q₂ qS) :
    edlEUFAdv g p C hC F ≤
      ((PMF.uniformOfFintype (ZMod p)).bind fun a => (PMF.uniformOfFintype (ZMod p)).bind fun b =>
        edlSimGame g p C hC F (g ^ a.val) (g ^ b.val)) true +
        (qS * (q₁ + qS) : ℝ≥0∞) / Fintype.card R + (qS * (q₂ + qS) : ℝ≥0∞) / p := by
  have hδ : (qS * (q₁ + qS) : ℝ≥0∞) / Fintype.card R + (qS * (q₂ + qS) : ℝ≥0∞) / p =
      Bd R p (qS * (([] : SimH1Table G M R p).length + q₁ + qS))
        (qS * (([] : H2Table G p).length + q₂ + qS)) := by
    simp only [Bd, List.length_nil, zero_add]
    push_cast; rw [div_eq_mul_inv, div_eq_mul_inv]
  rw [add_assoc, hδ]
  set δ := Bd R p (qS * (([] : SimH1Table G M R p).length + q₁ + qS))
        (qS * (([] : H2Table G p).length + q₂ + qS))
  unfold edlEUFAdv
  rw [real_eq, apply_eq_E]
  simp only [apply_eq_E, sim_eq]
  calc _ ≤ E (PMF.uniformOfFintype (ZMod p)) (fun x => E (PMF.uniformOfFintype (ZMod p)) fun b =>
        (E (F (g ^ x.val)) fun P => E (P.runSim g (g ^ x.val) (g ^ b.val) p C hC ([], [], []))
          (simFin g (g ^ x.val) (g ^ b.val) C hC)) + δ) := by
        refine E_mono _ fun x => ?_
        rw [← E_const (PMF.uniformOfFintype (ZMod p)) (E (F (g ^ x.val)) fun P =>
          E (P.runReal g p C hC x ([], [], [])) (realFin g (g ^ x.val) C hC))]
        refine E_mono _ fun b => ?_
        calc _ ≤ E (F (g ^ x.val)) (fun P => E (P.runSim g (g ^ x.val) (g ^ b.val) p C hC
              ([], [], [])) (simFin g (g ^ x.val) (g ^ b.val) C hC) + δ) :=
              E_mono_supp _ fun P hP => coupling hg C hC x b P q₁ q₂ qS (hF _ P hP) ([], [], [])
          _ = _ := by rw [E_add, E_const]
    _ = _ := by simp only [E_add, E_const]

end Coupling

end EDLSimPf

namespace EDLXPf

variable {G : Type*} [Group G] {g : G} {p : ℕ}

lemma gpow_add [NeZero p] (hg : orderOf g = p) (a b : ZMod p) :
    g ^ (a + b).val = g ^ a.val * g ^ b.val := by
  rw [← pow_add, ZMod.val_add]
  conv_rhs => rw [← pow_mod_orderOf, hg]

lemma gpow_mul [NeZero p] (hg : orderOf g = p) (a b : ZMod p) :
    (g ^ a.val) ^ b.val = g ^ (a * b).val := by
  rw [← pow_mul, ZMod.val_mul]
  conv_lhs => rw [← pow_mod_orderOf, hg]

lemma gpow_injective [NeZero p] (hg : orderOf g = p) :
    Function.Injective fun z : ZMod p => g ^ z.val := by
  intro a b hab
  apply ZMod.val_injective
  refine pow_injOn_Iio_orderOf ?_ ?_ hab <;> simp [Set.mem_Iio, hg, ZMod.val_lt]

lemma exists_gpow [NeZero p] (hg : IsCyclicGroupOfOrder g p) (h : G) :
    ∃ w : ZMod p, h = g ^ w.val := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hg.generates h)
  refine ⟨(k : ZMod p), ?_⟩
  rw [← zpow_natCast, ZMod.val_intCast, ← zpow_mod_orderOf, hg.orderOf_eq]

lemma gpow_neg [NeZero p] (hg : orderOf g = p) (a : ZMod p) : g ^ (-a).val = (g ^ a.val)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← gpow_add hg, neg_add_cancel, ZMod.val_zero, pow_zero]

lemma map_uniform_of_bijective {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    {f : α → β} (hf : Function.Bijective f) :
    (PMF.uniformOfFintype α).map f = PMF.uniformOfFintype β := by
  classical
  let e := Equiv.ofBijective f hf
  ext b
  rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · have hb : f (e.symm b) = b := e.apply_symm_apply b
    simp [PMF.uniformOfFintype_apply, Fintype.card_congr e, hb]
  · intro a ha
    have : b ≠ f a := fun h => ha (by rw [h]; exact (e.symm_apply_apply a).symm)
    simp [this]

lemma cp_ss [DecidableEq G] [Fact p.Prime] (hg : IsCyclicGroupOfOrder g p) (h X Y u v : G)
    (e s e' s' : ZMod p)
    (h₁ : cpAccepts g h X Y u v e s = true) (h₂ : cpAccepts g h X Y u v e' s' = true)
    (hne : e ≠ e') :
    X = g ^ ((s - s') * (e - e')⁻¹).val ∧ Y = h ^ ((s - s') * (e - e')⁻¹).val := by
  have ho := hg.orderOf_eq
  obtain ⟨w, rfl⟩ := exists_gpow hg h
  obtain ⟨a, rfl⟩ := exists_gpow hg X
  obtain ⟨b, rfl⟩ := exists_gpow hg Y
  obtain ⟨c, rfl⟩ := exists_gpow hg u
  obtain ⟨d, rfl⟩ := exists_gpow hg v
  simp only [cpAccepts, decide_eq_true_eq, gpow_mul ho, ← gpow_add ho] at h₁ h₂ ⊢
  have e₁ := gpow_injective ho h₁.1
  have e₂ := gpow_injective ho h₂.1
  have f₁ := gpow_injective ho h₁.2
  have f₂ := gpow_injective ho h₂.2
  have hd : e - e' ≠ 0 := sub_ne_zero.2 hne
  have hd' : (e - e') * (e - e')⁻¹ = 1 := mul_inv_cancel₀ hd
  constructor
  · congr 2
    linear_combination (-(e - e')⁻¹) * (e₁ - e₂) - a * hd'
  · congr 2
    linear_combination (-(e - e')⁻¹) * (f₁ - f₂) - b * hd'

end EDLXPf

namespace EDLXPf

lemma pure_true (b : Bool) : (PMF.pure b) true = if b then 1 else 0 := by
  cases b <;> simp

lemma bind_le {α β : Type*} (q : PMF α) (f : α → PMF β) (b : β) (c : ℝ≥0∞)
    (h : ∀ a ∈ q.support, f a b ≤ c) : q.bind f b ≤ c := by
  rw [PMF.bind_apply]
  calc ∑' a, q a * f a b ≤ ∑' a, q a * c := by
        refine ENNReal.tsum_le_tsum fun a => ?_
        by_cases ha : q a = 0
        · simp [ha]
        · exact by gcongr; exact h a ((PMF.mem_support_iff q a).2 ha)
    _ = c := by rw [ENNReal.tsum_mul_right, q.tsum_coe, one_mul]

lemma bind_finset_eq_sum {α β : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → PMF β) (b : β) :
    (PMF.uniformOfFinset s hs).bind f b = ∑ a ∈ s, (s.card : ℝ≥0∞)⁻¹ * f a b := by
  classical
  rw [PMF.bind_apply, tsum_eq_sum (s := s)]
  · exact Finset.sum_congr rfl fun a ha => by rw [PMF.uniformOfFinset_apply_of_mem hs ha]
  · intro a ha; rw [PMF.uniformOfFinset_apply_of_notMem hs ha, zero_mul]

lemma sum_good_le {ι : Type*} (C : Finset ι) (good : ι → Prop) [DecidablePred good]
    (huniq : ∀ e e', good e → good e' → e = e') (f : ι → ℝ≥0∞)
    (hf : ∀ e, f e ≤ if good e then 1 else 0) :
    ∑ e ∈ C, (C.card : ℝ≥0∞)⁻¹ * f e ≤ (C.card : ℝ≥0∞)⁻¹ := by
  calc ∑ e ∈ C, (C.card : ℝ≥0∞)⁻¹ * f e
      ≤ ∑ e ∈ C, (C.card : ℝ≥0∞)⁻¹ * (if good e then 1 else 0) :=
        Finset.sum_le_sum fun e _ => by gcongr; exact hf e
    _ = (C.card : ℝ≥0∞)⁻¹ * ((C.filter good).card : ℝ≥0∞) := by
        rw [← Finset.mul_sum, Finset.sum_boole]
    _ ≤ (C.card : ℝ≥0∞)⁻¹ * 1 := by
        gcongr
        have : (C.filter good).card ≤ 1 := Finset.card_le_one.2 fun a ha b hb =>
          huniq a b (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2
        exact_mod_cast this
    _ = _ := mul_one _

lemma good_unique {G : Type*} [Group G] [DecidableEq G] {g : G} {p : ℕ} [Fact p.Prime]
    (hg : IsCyclicGroupOfOrder g p) {h X Y : G} (hDH : ¬ IsDHTuple g h X Y p) (u w : G)
    (e e' : ZMod p) (h1 : ∃ s, cpAccepts g h X Y u w e s = true)
    (h2 : ∃ s, cpAccepts g h X Y u w e' s = true) : e = e' := by
  by_contra hne
  obtain ⟨s, hs⟩ := h1
  obtain ⟨s', hs'⟩ := h2
  obtain ⟨hx, hy⟩ := cp_ss hg h X Y u w e s e' s' hs hs' hne
  exact hDH ⟨_, hx, hy⟩

end EDLXPf

namespace EDLXPf

lemma lookup_mem {α β : Type*} [BEq α] [LawfulBEq α] (T : List (α × β)) (y : α) (e : β)
    (h : T.lookup y = some e) : (y, e) ∈ T := by
  induction T with
  | nil => simp at h
  | cons a T ih =>
    obtain ⟨k, b⟩ := a
    simp only [List.lookup] at h
    split at h
    · rename_i hk
      have : y = k := by simpa using hk
      subst this; cases h; simp
    · exact List.mem_cons_of_mem _ (ih h)

lemma sum_hash_le {ι : Type*} (C : Finset ι) (hC : C.Nonempty) (good : ι → Prop)
    [DecidablePred good] (huniq : ∀ e e', good e → good e' → e = e') (f : ι → ℝ≥0∞) (c : ℝ≥0∞)
    (hf : ∀ e, f e ≤ (if good e then 1 else 0) + c) :
    ∑ e ∈ C, (C.card : ℝ≥0∞)⁻¹ * f e ≤ (C.card : ℝ≥0∞)⁻¹ + c := by
  have hk : (C.card : ℝ≥0∞) * (C.card : ℝ≥0∞)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (by exact_mod_cast hC.card_pos.ne') (ENNReal.natCast_ne_top _)
  calc ∑ e ∈ C, (C.card : ℝ≥0∞)⁻¹ * f e
      ≤ ∑ e ∈ C, ((C.card : ℝ≥0∞)⁻¹ * (if good e then 1 else 0) + (C.card : ℝ≥0∞)⁻¹ * c) :=
        Finset.sum_le_sum fun e _ => by rw [← mul_add]; gcongr; exact hf e
    _ = ∑ e ∈ C, (C.card : ℝ≥0∞)⁻¹ * (if good e then 1 else 0) +
          (C.card : ℝ≥0∞) * ((C.card : ℝ≥0∞)⁻¹ * c) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (C.card : ℝ≥0∞)⁻¹ + c := by
        rw [← mul_assoc, hk, one_mul]
        gcongr
        exact sum_good_le C good huniq _ fun e => le_rfl

section EDL

variable {G : Type*} [Group G] [DecidableEq G] {M : Type*} [DecidableEq M] {R : Type*}
  [DecidableEq R] [Fintype R] [Nonempty R] {p : ℕ}

def Good (g h X Y u v : G) (e : ZMod p) : Prop := ∃ s, cpAccepts g h X Y u v e s = true

def Clean1 (g B : G) (T : SimH1Table G M R p) (Q : List M) : Prop :=
  ∀ ent ∈ T, ent.1.1 ∉ Q → ent.2.2.2 = true ∧ ent.2.1 = B * g ^ ent.2.2.1.val

def Clean2 (g A : G) (T : H2Table G p) : Prop :=
  ∀ ent ∈ T, ¬ IsDHTuple g ent.1.1 A ent.1.2.1 p →
    ¬ Good g ent.1.1 A ent.1.2.1 ent.1.2.2.1 ent.1.2.2.2 ent.2

def redf (A : G) (o : Bool × (G × ZMod p × Bool) × G) : G :=
  if o.1 = true ∧ o.2.1.2.2 = true then o.2.2 * (A ^ o.2.1.2.1.val)⁻¹ else 1

def badf (A z : G) (o : Bool × (G × ZMod p × Bool) × G) : Bool :=
  decide (o.1 = true ∧ redf A o ≠ z)

noncomputable def finOut [NeZero p] (g A B : G) (C : Finset (ZMod p)) (hC : C.Nonempty)
    (out : (M × R × G × G × G × ZMod p) × SimState G M R p) :
    PMF (Bool × (G × ZMod p × Bool) × G) :=
  (simH1Query g B p out.2.1 (out.1.1, out.1.2.1)).bind fun hT =>
    (h2Query C hC out.2.2.1 (hT.1.1, out.1.2.2.1, out.1.2.2.2.1, out.1.2.2.2.2.1)).map
      fun eT =>
        (cpAccepts g hT.1.1 A out.1.2.2.1 out.1.2.2.2.1 out.1.2.2.2.2.1 eT.1
            out.1.2.2.2.2.2 && !(out.2.2.2.contains out.1.1), hT.1, out.1.2.2.1)

lemma map_false_le {α : Type*} (q : PMF α) (f : α → Bool) (hf : ∀ a, f a = false) (c : ℝ≥0∞) :
    q.map f true ≤ c := by
  rw [← PMF.bind_pure_comp]
  refine (bind_le _ _ _ 0 fun a _ => ?_).trans bot_le
  simp [hf a]

lemma fin_step [Fact p.Prime] (g : G) (hg : IsCyclicGroupOfOrder g p) (a b : ZMod p)
    (C : Finset (ZMod p)) (hC : C.Nonempty) (T2 : H2Table G p) (hT2 : Clean2 g (g ^ a.val) T2)
    (Q : List M) (m : M) (Y u w : G) (s : ZMod p) (ent : G × ZMod p × Bool)
    (hcond : m ∉ Q → ent.2.2 = true ∧ ent.1 = g ^ b.val * g ^ ent.2.1.val) :
    ((h2Query C hC T2 (ent.1, Y, u, w)).map fun eT =>
        (cpAccepts g ent.1 (g ^ a.val) Y u w eT.1 s && !(Q.contains m), ent, Y)).map
      (badf (g ^ a.val) (g ^ (a * b).val)) true ≤ (C.card : ℝ≥0∞)⁻¹ := by
  classical
  have ho := hg.orderOf_eq
  rw [PMF.map_comp]
  by_cases hm : m ∈ Q
  · exact map_false_le _ _ (fun eT => by simp [badf, hm]) _
  obtain ⟨hfl, hhv⟩ := hcond hm
  obtain ⟨hv, t, fl⟩ := ent
  simp only at hfl hhv
  subst hfl hhv
  by_cases hdh : IsDHTuple g (g ^ b.val * g ^ t.val) (g ^ a.val) Y p
  · obtain ⟨x, hx, hy⟩ := hdh
    have hxa : x = a := gpow_injective ho hx.symm
    subst hxa
    have key : Y * ((g ^ x.val) ^ t.val)⁻¹ = g ^ (x * b).val := by
      rw [hy, ← gpow_add ho, gpow_mul ho, gpow_mul ho, ← gpow_neg ho, ← gpow_add ho]
      congr 2; ring
    exact map_false_le _ _ (fun eT => by
      cases hc : cpAccepts g (g ^ b.val * g ^ t.val) (g ^ x.val) Y u w eT.1 s <;>
        simp [badf, redf, hm, key, hc]) _
  · unfold h2Query
    cases hl : T2.lookup (g ^ b.val * g ^ t.val, Y, u, w) with
    | some e =>
      simp only [PMF.pure_map]
      have hng := hT2 _ (lookup_mem T2 _ _ hl) hdh
      have hacc : cpAccepts g (g ^ b.val * g ^ t.val) (g ^ a.val) Y u w e s = false := by
        simpa using fun h' => hng ⟨s, h'⟩
      simp [badf, hacc]
    | none =>
      simp only
      rw [PMF.map_comp, ← PMF.bind_pure_comp, bind_finset_eq_sum]
      refine sum_good_le C (fun e => Good g (g ^ b.val * g ^ t.val) (g ^ a.val) Y u w e)
        (fun e e' h1 h2 => good_unique hg hdh u w e e' h1 h2) _ fun e => ?_
      simp only [Function.comp_apply, pure_true]
      split_ifs with h1 h2 <;> try simp
      exact h2 ⟨s, by simp [badf] at h1; exact h1.1.1⟩

omit [DecidableEq G] in
lemma dh_prog [NeZero p] (g : G) (hg : IsCyclicGroupOfOrder g p) (a t : ZMod p) :
    IsDHTuple g (g ^ t.val) (g ^ a.val) ((g ^ a.val) ^ t.val) p :=
  ⟨a, rfl, by rw [gpow_mul hg.orderOf_eq, gpow_mul hg.orderOf_eq, mul_comm]⟩

lemma main [Fact p.Prime] (g : G) (hg : IsCyclicGroupOfOrder g p) (a b : ZMod p)
    (C : Finset (ZMod p)) (hC : C.Nonempty) :
    ∀ (P : EDLProg G M R p) (q₁ q₂ qS : ℕ), P.Within q₁ q₂ qS → ∀ S : SimState G M R p,
      Clean1 g (g ^ b.val) S.1 S.2.2 → Clean2 g (g ^ a.val) S.2.1 →
      ((P.runSim g (g ^ a.val) (g ^ b.val) p C hC S).bind fun out =>
        (finOut g (g ^ a.val) (g ^ b.val) C hC out).map
          (badf (g ^ a.val) (g ^ (a * b).val))) true ≤
        (q₂ : ℝ≥0∞) * (C.card : ℝ≥0∞)⁻¹ + (C.card : ℝ≥0∞)⁻¹ := by
  classical
  intro P
  induction P with
  | done m ρ Y u w s =>
    intro q₁ q₂ qS _ S h1 h2
    obtain ⟨T1, T2, Q⟩ := S
    simp only [EDLProg.runSim, PMF.pure_bind]
    refine le_trans ?_ le_add_self
    unfold finOut simH1Query
    simp only [PMF.map_bind]
    cases hl : T1.lookup (m, ρ) with
    | some ent =>
      simp only [PMF.pure_bind]
      exact fin_step g hg a b C hC T2 h2 Q m Y u w s ent
        (fun hm => h1 _ (lookup_mem T1 _ _ hl) hm)
    | none =>
      simp only [PMF.bind_map]
      refine bind_le _ _ _ _ fun t _ => ?_
      exact fin_step g hg a b C hC T2 h2 Q m Y u w s _ (fun _ => ⟨rfl, rfl⟩)
  | hash₁ m ρ k ih =>
    intro q₁ q₂ qS hW S h1 h2
    obtain ⟨_, hk⟩ := hW
    obtain ⟨T1, T2, Q⟩ := S
    simp only [EDLProg.runSim, PMF.bind_bind]
    unfold simH1Query
    cases hl : T1.lookup (m, ρ) with
    | some ent =>
      simp only [PMF.pure_bind]
      exact ih _ _ _ _ (hk _) _ h1 h2
    | none =>
      simp only [PMF.bind_map]
      refine bind_le _ _ _ _ fun t _ => ?_
      refine ih _ _ _ _ (hk _) _ ?_ h2
      intro ent hent hnot
      rcases List.mem_cons.1 hent with rfl | hent
      · exact ⟨rfl, rfl⟩
      · exact h1 ent hent hnot
  | hash₂ hh Y u w k ih =>
    intro q₁ q₂ qS hW S h1 h2
    obtain ⟨hq, hk⟩ := hW
    obtain ⟨T1, T2, Q⟩ := S
    have hb : ∀ e T', Clean2 g (g ^ a.val) T' →
        (((k e).runSim g (g ^ a.val) (g ^ b.val) p C hC (T1, T', Q)).bind fun out =>
          (finOut g (g ^ a.val) (g ^ b.val) C hC out).map
            (badf (g ^ a.val) (g ^ (a * b).val))) true ≤
          (q₂ : ℝ≥0∞) * (C.card : ℝ≥0∞)⁻¹ := by
      intro e T' hT'
      refine (ih e q₁ (q₂ - 1) qS (hk e) (T1, T', Q) h1 hT').trans (le_of_eq ?_)
      conv_rhs => rw [← Nat.sub_add_cancel hq]
      push_cast; ring
    simp only [EDLProg.runSim, PMF.bind_bind]
    unfold h2Query
    cases hl : T2.lookup (hh, Y, u, w) with
    | some e =>
      simp only [PMF.pure_bind]
      exact (hb e T2 h2).trans le_self_add
    | none =>
      simp only [PMF.bind_map]
      rw [bind_finset_eq_sum, add_comm]
      by_cases hdh : IsDHTuple g hh (g ^ a.val) Y p
      · refine sum_hash_le C hC (fun _ => False) (fun _ _ h => h.elim) _ _ fun e => ?_
        simp only [Function.comp_apply, if_false, zero_add]
        refine hb e _ ?_
        intro ent hent hnot
        rcases List.mem_cons.1 hent with rfl | hent
        · exact absurd hdh hnot
        · exact h2 ent hent hnot
      refine sum_hash_le C hC (fun e => Good g hh (g ^ a.val) Y u w e)
        (fun e e' g1 g2 => good_unique hg hdh u w e e' g1 g2) _ _ fun e => ?_
      simp only [Function.comp_apply]
      split_ifs with hgood
      · exact (PMF.coe_le_one _ _).trans le_self_add
      · refine (hb e _ ?_).trans le_add_self
        intro ent hent hnot
        rcases List.mem_cons.1 hent with rfl | hent
        · exact hgood
        · exact h2 ent hent hnot
  | sign m k ih =>
    intro q₁ q₂ qS hW S h1 h2
    obtain ⟨_, hk⟩ := hW
    obtain ⟨T1, T2, Q⟩ := S
    simp only [EDLProg.runSim, PMF.bind_bind]
    refine bind_le _ _ _ _ fun ρ _ => bind_le _ _ _ _ fun t _ =>
      bind_le _ _ _ _ fun e _ => bind_le _ _ _ _ fun s _ => ?_
    refine ih _ q₁ q₂ (qS - 1) (hk _) _ ?_ ?_
    · have hT' : Clean1 g (g ^ b.val) T1 (m :: Q) := fun ent hent hnot =>
        h1 ent hent fun hq => hnot (List.mem_cons_of_mem _ hq)
      dsimp only
      split
      · exact hT'
      · intro ent hent hnot
        rcases List.mem_cons.1 hent with rfl | hent
        · exact absurd List.mem_cons_self hnot
        · exact hT' ent hent hnot
    · dsimp only
      split
      · exact h2
      · intro ent hent hnot
        rcases List.mem_cons.1 hent with rfl | hent
        · exact absurd (dh_prog g hg a t) hnot
        · exact h2 ent hent hnot

omit [Group G] [DecidableEq G] in
lemma split_le {O : Type*} (μ : PMF O) (fst : O → Bool) (r : O → G) (z : G) (bad : O → Bool)
    (hbad : ∀ o, fst o = true → r o ≠ z → bad o = true) :
    μ.map fst true ≤ μ.map r z + μ.map bad true := by
  classical
  simp only [PMF.map_apply]
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun o => ?_
  by_cases h1 : fst o = true
  · by_cases h2 : r o = z
    · simp [h1, h2]
    · simp [h1, hbad o h1 h2]
  · simp [h1]

end EDL

end EDLXPf

theorem EDLXPf.extract {G : Type*} [Group G] [DecidableEq G] {M : Type*} [DecidableEq M] {R : Type*}
    [DecidableEq R] [Fintype R] [Nonempty R] (g : G) (p : ℕ) [Fact p.Prime] (hg : IsCyclicGroupOfOrder g p) (C : Finset (ZMod p))
    (hC : C.Nonempty) (q₁ q₂ qS : ℕ) (F : EDLForger G M R p)
    (hF : ∀ X, ∀ P ∈ (F X).support, P.Within q₁ q₂ qS) (a b : ZMod p) :
    edlSimGame g p C hC F (g ^ a.val) (g ^ b.val) true ≤
      edlRed g p C hC F (g ^ a.val) (g ^ b.val) (g ^ (a * b).val) +
        ((q₂ + 1 : ℕ) : ℝ≥0∞) / C.card := by
  classical
  have hrun : edlSimRun g p C hC F (g ^ a.val) (g ^ b.val) = (F (g ^ a.val)).bind fun P =>
      (P.runSim g (g ^ a.val) (g ^ b.val) p C hC ([], [], [])).bind
        (EDLXPf.finOut g (g ^ a.val) (g ^ b.val) C hC) := rfl
  have hs := EDLXPf.split_le (edlSimRun g p C hC F (g ^ a.val) (g ^ b.val)) Prod.fst
    (EDLXPf.redf (g ^ a.val)) (g ^ (a * b).val) (EDLXPf.badf (g ^ a.val) (g ^ (a * b).val))
    (fun o h1 h2 => by simp [EDLXPf.badf, h1, h2])
  have hbad : (edlSimRun g p C hC F (g ^ a.val) (g ^ b.val)).map
      (EDLXPf.badf (g ^ a.val) (g ^ (a * b).val)) true ≤
      (q₂ : ℝ≥0∞) * (C.card : ℝ≥0∞)⁻¹ + (C.card : ℝ≥0∞)⁻¹ := by
    rw [hrun, PMF.map_bind]
    refine EDLXPf.bind_le _ _ _ _ fun P hP => ?_
    rw [PMF.map_bind]
    exact EDLXPf.main g hg a b C hC P q₁ q₂ qS (hF _ P hP) ([], [], [])
      (by intro ent hent; simp at hent) (by intro ent hent; simp at hent)
  refine hs.trans ?_
  have heq : ((q₂ + 1 : ℕ) : ℝ≥0∞) / C.card =
      (q₂ : ℝ≥0∞) * (C.card : ℝ≥0∞)⁻¹ + (C.card : ℝ≥0∞)⁻¹ := by
    rw [div_eq_mul_inv]; push_cast; ring
  rw [heq]
  exact add_le_add le_rfl hbad

namespace EDLSecPf

open EDLSimPf

lemma bind_pure_decide {α : Type*} [DecidableEq α] (μ : PMF α) (c : α) :
    (μ.bind fun Z => PMF.pure (decide (Z = c))) true = μ c := by
  rw [PMF.bind_apply, tsum_eq_single c]
  · simp
  · intro b hb; simp [hb]

lemma E_pure_decide {α : Type*} [DecidableEq α] (μ : PMF α) (c : α) :
    (E μ fun Z => (PMF.pure (decide (Z = c))) true) = μ c := by
  rw [← apply_eq_E]; exact bind_pure_decide μ c

theorem security {G : Type*} [Group G] [DecidableEq G] {M : Type*} [DecidableEq M] {R : Type*}
    [DecidableEq R] [Fintype R] [Nonempty R] (g : G) (p : ℕ) [Fact p.Prime]
    (hg : IsCyclicGroupOfOrder g p) (C : Finset (ZMod p))
    (hC : C.Nonempty) (q₁ q₂ qS : ℕ) (F : EDLForger G M R p)
    (hF : ∀ X, ∀ P ∈ (F X).support, P.Within q₁ q₂ qS) :
    (edlEUFAdv g p C hC F).toReal ≤
      (cdhAdv g p (edlRed g p C hC F)).toReal + (qS * (q₁ + qS) : ℝ) / Fintype.card R +
        (qS * (q₂ + qS) : ℝ) / p + (q₂ + 1 : ℝ) / C.card := by
  set δ1 : ℝ≥0∞ := (qS * (q₁ + qS) : ℝ≥0∞) / Fintype.card R
  set δ2 : ℝ≥0∞ := (qS * (q₂ + qS) : ℝ≥0∞) / p
  set κ : ℝ≥0∞ := ((q₂ + 1 : ℕ) : ℝ≥0∞) / C.card
  have h1 := EDLSimPf.main hg.orderOf_eq C hC q₁ q₂ qS F hF
  have h2 : ((PMF.uniformOfFintype (ZMod p)).bind fun a => (PMF.uniformOfFintype (ZMod p)).bind
      fun b => edlSimGame g p C hC F (g ^ a.val) (g ^ b.val)) true ≤
      cdhAdv g p (edlRed g p C hC F) + κ := by
    unfold cdhAdv cdhGame
    simp only [apply_eq_E, E_pure_decide]
    calc _ ≤ E (PMF.uniformOfFintype (ZMod p)) (fun a => E (PMF.uniformOfFintype (ZMod p))
          fun b => edlRed g p C hC F (g ^ a.val) (g ^ b.val) (g ^ (a * b).val) + κ) :=
          E_mono _ fun a => E_mono _ fun b =>
            EDLXPf.extract g p hg C hC q₁ q₂ qS F hF a b
      _ = _ := by simp only [E_add, E_const]
  have hε : edlEUFAdv g p C hC F ≤ cdhAdv g p (edlRed g p C hC F) + κ + δ1 + δ2 :=
    h1.trans (by gcongr)
  have hp0 : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast (NeZero.ne p)
  have hr0 : (Fintype.card R : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hc0 : (C.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 hC).ne'
  have hcdh : cdhAdv g p (edlRed g p C hC F) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)
  have e1 : δ1 = ((qS * (q₁ + qS) : ℕ) : ℝ≥0∞) / (Fintype.card R : ℕ) := by
    simp only [δ1]; push_cast; rfl
  have e2 : δ2 = ((qS * (q₂ + qS) : ℕ) : ℝ≥0∞) / (p : ℕ) := by simp only [δ2]; push_cast; rfl
  have hδ1 : δ1 ≠ ⊤ := by rw [e1]; exact ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hr0
  have hδ2 : δ2 ≠ ⊤ := by rw [e2]; exact ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hp0
  have hκ : κ ≠ ⊤ := ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hc0
  have r := ENNReal.toReal_mono (by simp [hcdh, hκ, hδ1, hδ2]) hε
  rw [ENNReal.toReal_add (by simp [hcdh, hκ, hδ1]) hδ2, ENNReal.toReal_add (by simp [hcdh, hκ]) hδ1,
    ENNReal.toReal_add hcdh hκ] at r
  have t1 : δ1.toReal = (qS * (q₁ + qS) : ℝ) / Fintype.card R := by
    rw [e1, ENNReal.toReal_div]; push_cast; rfl
  have t2 : δ2.toReal = (qS * (q₂ + qS) : ℝ) / p := by
    rw [e2, ENNReal.toReal_div]; push_cast; rfl
  have t3 : κ.toReal = (q₂ + 1 : ℝ) / C.card := by
    simp only [κ]; rw [ENNReal.toReal_div]; push_cast; rfl
  rw [t1, t2, t3] at r
  linarith

end EDLSecPf

open CityEDL CityKW CryptologyCity

theorem solution {G : Type*} [Group G] [DecidableEq G] {M : Type*} [DecidableEq M] {R : Type*}
    [DecidableEq R] [Fintype R] [Nonempty R] (g : G) (p : ℕ) [Fact p.Prime] (hg : IsCyclicGroupOfOrder g p) (C : Finset (ZMod p))
    (hC : C.Nonempty) (q₁ q₂ qS : ℕ) (F : EDLForger G M R p)
    (hF : ∀ X, ∀ P ∈ (F X).support, P.Within q₁ q₂ qS) :
    (edlEUFAdv g p C hC F).toReal ≤
      (cdhAdv g p (edlRed g p C hC F)).toReal + (qS * (q₁ + qS) : ℝ) / Fintype.card R +
        (qS * (q₂ + qS) : ℝ) / p + (q₂ + 1 : ℝ) / C.card :=
  EDLSecPf.security g p hg C hC q₁ q₂ qS F hF

