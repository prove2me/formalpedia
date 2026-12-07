-- Prove2me | solution 1 for CityKW.kw_security
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-04T22:27:00.681523+00:00
-- url     : https://prove2.me/submissions/f0315176-95be-457a-a66c-a62cd111628a

import Mathlib
import Definitions.hex_cd.hex_b3.Def_CityKW

open scoped ENNReal
open CityKW CryptologyCity

namespace KWSimPf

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

section Tables

variable {M : Type*} [DecidableEq G] [DecidableEq M]

omit [Group G] in
lemma lookup_cons {β : Type*} (y y' : (G × G) × M) (b : β) (T : List (((G × G) × M) × β)) :
    ((y', b) :: T).lookup y = if y = y' then some b else T.lookup y := by
  by_cases h : y = y'
  · have : (y == y') = true := by simpa using h
    simp [List.lookup, this, h]
  · have : (y == y') = false := by simpa using h
    simp [List.lookup, this, h]

lemma mem_keys_of_lookup {β : Type*} (T : List (((G × G) × M) × β)) (y : (G × G) × M)
    (h : (T.lookup y).isSome = true) : y ∈ T.map Prod.fst := by
  induction T with
  | nil => simp [List.lookup] at h
  | cons ent T ih =>
    obtain ⟨y', b⟩ := ent
    rw [lookup_cons] at h
    split_ifs at h with hy
    · simp [hy]
    · exact List.mem_cons_of_mem _ (ih h)

/-- A uniformly random point `(g^r, h^r)` hits the table with probability at most `|T| / p`. -/
lemma collide_le {g : G} [NeZero p] (hg : orderOf g = p) (h : G) (T : KWTable G M p) (m : M) :
    (E (PMF.uniformOfFintype (ZMod p)) fun r =>
      if (T.lookup ((g ^ r.val, h ^ r.val), m)).isSome then 1 else 0) ≤
        T.length * (p : ℝ≥0∞)⁻¹ := by
  classical
  rw [E_uniform_zmod]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  gcongr
  set K := (T.map fun ent => ent.1.1.1).toFinset
  have hK : K.card ≤ T.length := (List.toFinset_card_le _).trans (by simp)
  have hinj : Set.InjOn (fun s : ZMod p => g ^ s.val)
      (Finset.univ.filter fun s : ZMod p => (T.lookup ((g ^ s.val, h ^ s.val), m)).isSome = true) := by
    intro a _ b _ hab
    exact gpow_injective hg hab
  have hmaps : ∀ s ∈ Finset.univ.filter
      fun s : ZMod p => (T.lookup ((g ^ s.val, h ^ s.val), m)).isSome = true,
      (fun s : ZMod p => g ^ s.val) s ∈ K := by
    intro s hs
    rw [Finset.mem_filter] at hs
    have := mem_keys_of_lookup T _ hs.2
    simp only [K, List.mem_toFinset, List.mem_map]
    obtain ⟨ent, hent, he⟩ := List.mem_map.1 this
    exact ⟨ent, hent, by rw [he]⟩
  exact_mod_cast (Finset.card_le_card_of_injOn _ hmaps hinj).trans hK

end Tables

section Coupling

variable {M : Type*} [DecidableEq G] [DecidableEq M]

/-- Final verification indicator. -/
noncomputable def fin (g h X Y : G) (C : Finset (ZMod p)) (hC : C.Nonempty)
    (out : (M × G × G × ZMod p) × KWTable G M p × List M) : ℝ≥0∞ :=
  ((kwRO C hC out.2.1 ((out.1.2.1, out.1.2.2.1), out.1.1)).map fun eT =>
    cpAccepts g h X Y out.1.2.1 out.1.2.2.1 eT.1 out.1.2.2.2 && !(out.2.2.contains out.1.1)) true

lemma coupling {g : G} [NeZero p] (hg : orderOf g = p) (h : G) (hh : h ^ p = 1)
    (C : Finset (ZMod p)) (hC : C.Nonempty) (x : ZMod p) (P : KWProg G M p) :
    ∀ qh qs, P.Within qh qs → ∀ (T : KWTable G M p) (Q : List M),
      E (P.runReal g h p C hC x T Q) (fin g h (g ^ x.val) (h ^ x.val) C hC) ≤
        E (P.runSim g h (g ^ x.val) (h ^ x.val) p C hC T Q)
          (fin g h (g ^ x.val) (h ^ x.val) C hC) +
        ((qs * (T.length + qh + qs) : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ := by
  induction P with
  | done m u w s =>
    intro qh qs _ T Q
    simp only [KWProg.runReal, KWProg.runSim, E_pure]
    exact le_self_add
  | hash u w m k ih =>
    intro qh qs hW T Q
    obtain ⟨hpos, hW'⟩ := hW
    simp only [KWProg.runReal, KWProg.runSim, E_bind]
    have hT : ∀ eT ∈ (kwRO C hC T ((u, w), m)).support, eT.2.length ≤ T.length + 1 := by
      intro eT heT
      unfold kwRO at heT
      split at heT
      · rw [PMF.support_pure] at heT; rw [heT]; simp
      · rw [PMF.support_map] at heT
        obtain ⟨e, _, rfl⟩ := heT; simp
    calc _ ≤ E (kwRO C hC T ((u, w), m)) (fun eT =>
          E ((k eT.1).runSim g h (g ^ x.val) (h ^ x.val) p C hC eT.2 Q)
            (fin g h (g ^ x.val) (h ^ x.val) C hC) +
          ((qs * (T.length + qh + qs) : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹) := by
          refine E_mono_supp _ fun eT heT => (ih eT.1 (qh - 1) qs (hW' _) eT.2 Q).trans ?_
          have := hT eT heT
          have h2 : qs * (eT.2.length + (qh - 1) + qs) ≤ qs * (T.length + qh + qs) :=
            Nat.mul_le_mul_left _ (by omega)
          exact add_le_add le_rfl (mul_le_mul' ((Nat.cast_le (α := ℝ≥0∞)).2 h2) (le_refl ((p : ℝ≥0∞)⁻¹)))
      _ = _ := by rw [E_add, E_const]
  | sign m k ih =>
    intro qh qs hW T Q
    obtain ⟨hpos, hW'⟩ := hW
    set X := g ^ x.val
    set Y := h ^ x.val
    set B : ℝ≥0∞ := (((qs - 1) * (T.length + qh + qs) : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹
    set F := fin g h X Y (M := M) C hC
    -- the simulated value after reparametrization, as a function of `r` and `e`
    set S : ZMod p → ZMod p → ℝ≥0∞ := fun r e =>
      E ((k (g ^ r.val, h ^ r.val, r + e * x)).runSim g h X Y p C hC
        (match T.lookup ((g ^ r.val, h ^ r.val), m) with
          | some _ => T
          | none => (((g ^ r.val, h ^ r.val), m), e) :: T) (m :: Q)) F
    have hstep : ∀ r, (E (kwRO C hC T ((g ^ r.val, h ^ r.val), m)) fun eT =>
          E ((k (g ^ r.val, h ^ r.val, r + eT.1 * x)).runReal g h p C hC x eT.2 (m :: Q)) F) ≤
        (if (T.lookup ((g ^ r.val, h ^ r.val), m)).isSome then 1 else 0) +
          ((E (PMF.uniformOfFinset C hC) fun e => S r e) + B) := by
      intro r
      rcases hL : T.lookup ((g ^ r.val, h ^ r.val), m) with _ | e0
      · simp only [kwRO, hL, E_map, Function.comp_def, Option.isSome_none, Bool.false_eq_true,
          if_false, zero_add, S]
        rw [← E_const (PMF.uniformOfFinset C hC) B, ← E_add]
        refine E_mono _ fun e => (ih _ qh (qs - 1) (hW' _) _ (m :: Q)).trans ?_
        refine add_le_add le_rfl (le_of_eq ?_)
        simp only [B, List.length_cons]
        have : T.length + 1 + qh + (qs - 1) = T.length + qh + qs := by omega
        rw [this]
      · simp only [Option.isSome_some, if_true]
        refine le_trans ?_ le_self_add
        simp only [kwRO, hL, E_pure]
        exact E_le_one _ fun _ => PMF.coe_le_one _ _
    have hsim : (E (PMF.uniformOfFinset C hC) fun e => E (PMF.uniformOfFintype (ZMod p)) fun s =>
          E ((k (g ^ s.val * (X ^ e.val)⁻¹, h ^ s.val * (Y ^ e.val)⁻¹, s)).runSim g h X Y p C hC
            (match T.lookup ((g ^ s.val * (X ^ e.val)⁻¹, h ^ s.val * (Y ^ e.val)⁻¹), m) with
              | some _ => T
              | none => (((g ^ s.val * (X ^ e.val)⁻¹, h ^ s.val * (Y ^ e.val)⁻¹), m), e) :: T)
            (m :: Q)) F) =
        E (PMF.uniformOfFintype (ZMod p)) fun r => E (PMF.uniformOfFinset C hC) fun e => S r e := by
      refine (congrArg _ (funext fun e => ?_)).trans (E_comm _ _ _)
      rw [← E_uniform_add (e * x)]
      refine congrArg _ (funext fun r => ?_)
      have hg1 : g ^ p = 1 := by rw [← hg]; exact pow_orderOf_eq_one g
      have hu : g ^ (r + e * x).val * (X ^ e.val)⁻¹ = g ^ r.val := by
        simp only [X]
        rw [pw_add g hg1, pw_mul g hg1, mul_comm x e, mul_inv_cancel_right]
      have hv : h ^ (r + e * x).val * (Y ^ e.val)⁻¹ = h ^ r.val := by
        simp only [Y]
        rw [pw_add h hh, pw_mul h hh, mul_comm x e, mul_inv_cancel_right]
      simp only [S, hu, hv]
    simp only [KWProg.runReal, KWProg.runSim, E_bind]
    have key : (T.length : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ + B ≤
        ((qs * (T.length + qh + qs) : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ := by
      simp only [B]
      rw [← add_mul]
      gcongr
      have : T.length + (qs - 1) * (T.length + qh + qs) ≤ qs * (T.length + qh + qs) := by
        rcases qs with _ | qs
        · omega
        · simp only [Nat.add_sub_cancel, Nat.succ_mul]; omega
      exact_mod_cast this
    calc _ ≤ E (PMF.uniformOfFintype (ZMod p)) (fun r =>
          (if (T.lookup ((g ^ r.val, h ^ r.val), m)).isSome then 1 else 0) +
            ((E (PMF.uniformOfFinset C hC) fun e => S r e) + B)) := E_mono _ hstep
      _ ≤ (T.length : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ +
            ((E (PMF.uniformOfFintype (ZMod p)) fun r => E (PMF.uniformOfFinset C hC) fun e => S r e)
              + B) := by
          rw [E_add, E_add, E_const]
          gcongr
          exact collide_le hg h T m
      _ ≤ _ := by
          rw [← hsim, add_left_comm]
          exact add_le_add le_rfl key

lemma main {g : G} [NeZero p] (hg : orderOf g = p) (C : Finset (ZMod p))
    (hC : C.Nonempty) (qH qS : ℕ) (A : KWForger G M p)
    (hA : ∀ h X Y, ∀ P ∈ (A h X Y).support, P.Within qH qS) :
    kwEUFAdv g p C hC A ≤
      ((PMF.uniformOfFintype (ZMod p)).bind fun x => (PMF.uniformOfFintype (ZMod p)).bind fun y =>
        kwSimGame g p C hC A (g ^ y.val) (g ^ x.val) ((g ^ y.val) ^ x.val)) true +
        (qS * (qH + qS) : ℝ≥0∞) / p := by
  have hδ : (qS * (qH + qS) : ℝ≥0∞) / p =
      ((qS * (([] : KWTable G M p).length + qH + qS) : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ := by
    simp only [List.length_nil, zero_add]
    push_cast; rw [div_eq_mul_inv]
  have hg1 : g ^ p = 1 := by rw [← hg]; exact pow_orderOf_eq_one g
  rw [hδ]
  set c := ((qS * (([] : KWTable G M p).length + qH + qS) : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹
  unfold kwEUFAdv kwEUFGame kwSimGame
  rw [apply_eq_E, apply_eq_E]
  calc _ ≤ E (PMF.uniformOfFintype (ZMod p)) (fun x =>
        ((PMF.uniformOfFintype (ZMod p)).bind fun y =>
          (A (g ^ y.val) (g ^ x.val) ((g ^ y.val) ^ x.val)).bind fun P =>
            (P.runSim g (g ^ y.val) (g ^ x.val) ((g ^ y.val) ^ x.val) p C hC [] []).bind fun out =>
              (kwRO C hC out.2.1 ((out.1.2.1, out.1.2.2.1), out.1.1)).map fun eT =>
                cpAccepts g (g ^ y.val) (g ^ x.val) ((g ^ y.val) ^ x.val) out.1.2.1 out.1.2.2.1
                  eT.1 out.1.2.2.2 && !(out.2.2.contains out.1.1)) true + c) := by
        refine E_mono _ fun x => ?_
        rw [apply_eq_E, apply_eq_E]
        calc _ ≤ E (PMF.uniformOfFintype (ZMod p)) (fun y =>
              ((A (g ^ y.val) (g ^ x.val) ((g ^ y.val) ^ x.val)).bind fun P =>
                (P.runSim g (g ^ y.val) (g ^ x.val) ((g ^ y.val) ^ x.val) p C hC [] []).bind
                  fun out =>
                  (kwRO C hC out.2.1 ((out.1.2.1, out.1.2.2.1), out.1.1)).map fun eT =>
                    cpAccepts g (g ^ y.val) (g ^ x.val) ((g ^ y.val) ^ x.val) out.1.2.1
                      out.1.2.2.1 eT.1 out.1.2.2.2 && !(out.2.2.contains out.1.1)) true + c) := by
              refine E_mono _ fun y => ?_
              have hh : (g ^ y.val) ^ p = 1 := by
                rw [← pow_mul, mul_comm, pow_mul, hg1, one_pow]
              rw [apply_eq_E, apply_eq_E]
              calc _ ≤ E (A (g ^ y.val) (g ^ x.val) ((g ^ y.val) ^ x.val)) (fun P =>
                    E (P.runSim g (g ^ y.val) (g ^ x.val) ((g ^ y.val) ^ x.val) p C hC [] [])
                      (fin g (g ^ y.val) (g ^ x.val) ((g ^ y.val) ^ x.val) C hC) + c) := by
                    refine E_mono_supp _ fun P hP => ?_
                    rw [apply_eq_E]
                    exact coupling hg (g ^ y.val) hh C hC x P qH qS (hA _ _ _ P hP) [] []
                _ = _ := by rw [E_add, E_const]; rfl
          _ = _ := by rw [E_add, E_const]
    _ = _ := by rw [E_add, E_const]

end Coupling

end KWSimPf

namespace KWCPPf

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

end KWCPPf

namespace KWCPPf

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

end KWCPPf

namespace KWCPPf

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

section KW

variable {G : Type*} [Group G] [DecidableEq G] {M : Type*} [DecidableEq M] {p : ℕ}

def Good (g h X Y : G) (y : G × G) (e : ZMod p) : Prop :=
  ∃ s, cpAccepts g h X Y y.1 y.2 e s = true

def Clean (g h X Y : G) (T : KWTable G M p) (Q : List M) : Prop :=
  ∀ ent ∈ T, ent.1.2 ∉ Q → ¬ Good g h X Y ent.1.1 ent.2

noncomputable def fin (g h X Y : G) (C : Finset (ZMod p)) (hC : C.Nonempty)
    (out : (M × G × G × ZMod p) × KWTable G M p × List M) : PMF Bool :=
  (kwRO C hC out.2.1 ((out.1.2.1, out.1.2.2.1), out.1.1)).map fun eT =>
    cpAccepts g h X Y out.1.2.1 out.1.2.2.1 eT.1 out.1.2.2.2 && !(out.2.2.contains out.1.1)

lemma fin_le [Fact p.Prime] (g : G) (hg : IsCyclicGroupOfOrder g p) (h X Y : G)
    (hDH : ¬ IsDHTuple g h X Y p) (C : Finset (ZMod p)) (hC : C.Nonempty)
    (m : M) (u w : G) (s : ZMod p) (T : KWTable G M p) (Q : List M) (hT : Clean g h X Y T Q) :
    fin g h X Y C hC ((m, u, w, s), T, Q) true ≤ (C.card : ℝ≥0∞)⁻¹ := by
  classical
  unfold fin kwRO
  dsimp only
  cases hl : T.lookup ((u, w), m) with
  | some e =>
    simp only [PMF.pure_map, pure_true]
    have : (cpAccepts g h X Y u w e s && !Q.contains m) = false := by
      by_cases hm : m ∈ Q
      · simp [hm]
      · have hmem := lookup_mem T _ _ hl
        have hng := hT _ hmem hm
        have : cpAccepts g h X Y u w e s = false := by
          simpa using fun h' => hng ⟨s, h'⟩
        simp [this]
    rw [this]; simp
  | none =>
    simp only
    rw [← PMF.bind_pure_comp, PMF.bind_map, bind_finset_eq_sum]
    refine sum_good_le C (fun e => Good g h X Y (u, w) e)
      (fun e e' h1 h2 => good_unique hg hDH u w e e' h1 h2) _ fun e => ?_
    simp only [Function.comp_apply, pure_true]
    split_ifs with h1 h2 <;> try simp
    exact h2 ⟨s, by simp only [Bool.and_eq_true] at h1; exact h1.1⟩

lemma main [Fact p.Prime] (g : G) (hg : IsCyclicGroupOfOrder g p) (h X Y : G)
    (hDH : ¬ IsDHTuple g h X Y p) (C : Finset (ZMod p)) (hC : C.Nonempty) :
    ∀ (P : KWProg G M p) (qH qS : ℕ), P.Within qH qS → ∀ (T : KWTable G M p) (Q : List M),
      Clean g h X Y T Q →
      ((P.runSim g h X Y p C hC T Q).bind (fin g h X Y C hC)) true ≤
        (qH : ℝ≥0∞) * (C.card : ℝ≥0∞)⁻¹ + (C.card : ℝ≥0∞)⁻¹ := by
  classical
  intro P
  induction P with
  | done m u w s =>
    intro qH qS _ T Q hT
    simp only [KWProg.runSim, PMF.pure_bind]
    exact (fin_le g hg h X Y hDH C hC m u w s T Q hT).trans le_add_self
  | hash u w m k ih =>
    intro qH qS hW T Q hT
    obtain ⟨hq, hk⟩ := hW
    have hb : ∀ e T', Clean g h X Y T' Q →
        ((k e).runSim g h X Y p C hC T' Q).bind (fin g h X Y C hC) true ≤
          (qH : ℝ≥0∞) * (C.card : ℝ≥0∞)⁻¹ := by
      intro e T' hT'
      refine (ih e (qH - 1) qS (hk e) T' Q hT').trans (le_of_eq ?_)
      conv_rhs => rw [← Nat.sub_add_cancel hq]
      push_cast; ring
    simp only [KWProg.runSim, PMF.bind_bind]
    unfold kwRO
    cases hl : T.lookup ((u, w), m) with
    | some e =>
      simp only [PMF.pure_bind]
      exact (hb e T hT).trans le_self_add
    | none =>
      simp only [PMF.bind_map]
      rw [bind_finset_eq_sum, add_comm]
      refine sum_hash_le C hC (fun e => Good g h X Y (u, w) e)
        (fun e e' h1 h2 => good_unique hg hDH u w e e' h1 h2) _ _ fun e => ?_
      simp only [Function.comp_apply]
      split_ifs with hgood
      · exact (PMF.coe_le_one _ _).trans le_self_add
      · refine (hb e _ ?_).trans le_add_self
        intro ent hent hnot
        rcases List.mem_cons.1 hent with rfl | hent
        · exact hgood
        · exact hT ent hent hnot
  | sign m k ih =>
    intro qH qS hW T Q hT
    obtain ⟨_, hk⟩ := hW
    simp only [KWProg.runSim, PMF.bind_bind]
    refine bind_le _ _ _ _ fun e _ => bind_le _ _ _ _ fun s _ => ?_
    refine ih _ qH (qS - 1) (hk _) _ _ ?_
    have hT' : Clean g h X Y T (m :: Q) := fun ent hent hnot =>
      hT ent hent fun hq => hnot (List.mem_cons_of_mem _ hq)
    split
    · exact hT'
    · intro ent hent hnot
      rcases List.mem_cons.1 hent with rfl | hent
      · exact absurd (List.mem_cons_self) hnot
      · exact hT' ent hent hnot

end KW

theorem nonDH {G : Type*} [Group G] [DecidableEq G] {M : Type*} [DecidableEq M]
    (g : G) (p : ℕ) [Fact p.Prime] (hg : IsCyclicGroupOfOrder g p) (C : Finset (ZMod p))
    (hC : C.Nonempty) (qH qS : ℕ) (A : KWForger G M p)
    (hA : ∀ h X Y, ∀ P ∈ (A h X Y).support, P.Within qH qS) (h X Y : G)
    (hDH : ¬ IsDHTuple g h X Y p) :
    kwSimGame g p C hC A h X Y true ≤ ((qH + 1 : ℕ) : ℝ≥0∞) / C.card := by
  have hb := KWCPPf.bind_le (A h X Y) _ true
    ((qH : ℝ≥0∞) * (C.card : ℝ≥0∞)⁻¹ + (C.card : ℝ≥0∞)⁻¹) fun P hP =>
      KWCPPf.main g hg h X Y hDH C hC P qH qS (hA h X Y P hP) [] [] (by intro ent hent; simp at hent)
  refine le_of_le_of_eq hb ?_
  rw [div_eq_mul_inv]; push_cast; ring

end KWCPPf

namespace KWSecPf

open KWSimPf

variable {G : Type*} [Group G] {p : ℕ}

lemma map_not_apply (μ : PMF Bool) (b : Bool) : (μ.map not) b = μ (!b) := by
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  cases b <;> simp

lemma bool_sum (μ : PMF Bool) : μ true + μ false = 1 := by
  have := μ.tsum_coe
  rw [tsum_fintype, Fintype.sum_bool] at this
  exact this

lemma ddh_bool (f : Bool → PMF Bool) :
    ((PMF.uniformOfFintype Bool).bind fun b => (f b).bind fun b' => PMF.pure (decide (b' = b))) true
      = 2⁻¹ * f false false + 2⁻¹ * f true true := by
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
  rw [add_comm]
  congr 2
  · rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]; simp
  · rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]; simp

lemma E_indicator_eq [NeZero p] (c : ZMod p) :
    E (PMF.uniformOfFintype (ZMod p)) (fun z => if z = c then 1 else 0) = (p : ℝ≥0∞)⁻¹ := by
  rw [E_uniform_zmod]
  simp

lemma E_mul_left {α : Type*} (μ : PMF α) (c : ℝ≥0∞) (F : α → ℝ≥0∞) :
    E μ (fun a => c * F a) = c * E μ F := by
  unfold E; rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun a => by ring

lemma E_le_one' {α : Type*} (μ : PMF α) (F : α → PMF Bool) (b : Bool) :
    E μ (fun a => F a b) ≤ 1 := E_le_one μ fun _ => PMF.coe_le_one _ _

variable [DecidableEq G] {M : Type*} [DecidableEq M]

theorem security (g : G) (p : ℕ) [Fact p.Prime] (hg : IsCyclicGroupOfOrder g p)
    (C : Finset (ZMod p)) (hC : C.Nonempty) (qH qS : ℕ) (A : KWForger G M p)
    (hA : ∀ h X Y, ∀ P ∈ (A h X Y).support, P.Within qH qS) :
    (kwEUFAdv g p C hC A).toReal ≤
      ddhAdv g p (kwRed g p C hC A) + (qS * (qH + qS) : ℝ) / p + 1 / p +
        (qH + 1 : ℝ) / C.card := by
  have hg1 : g ^ p = 1 := by rw [← hg.orderOf_eq]; exact pow_orderOf_eq_one g
  set U := PMF.uniformOfFintype (ZMod p)
  set Sm : G → G → G → ℝ≥0∞ := fun h X Y => kwSimGame g p C hC A h X Y true
  set Sf : G → G → G → ℝ≥0∞ := fun h X Y => kwSimGame g p C hC A h X Y false
  set a := E U fun x => E U fun y => Sm (g ^ y.val) (g ^ x.val) ((g ^ y.val) ^ x.val)
  set b := E U fun x => E U fun y => E U fun z => Sm (g ^ y.val) (g ^ x.val) (g ^ z.val)
  set b' := E U fun x => E U fun y => E U fun z => Sf (g ^ y.val) (g ^ x.val) (g ^ z.val)
  set δ : ℝ≥0∞ := (qS * (qH + qS) : ℝ≥0∞) / p
  set κ : ℝ≥0∞ := ((qH + 1 : ℕ) : ℝ≥0∞) / C.card
  -- step 1: simulation bound
  have h1 : kwEUFAdv g p C hC A ≤ a + δ := by
    have := main hg.orderOf_eq C hC qH qS A hA
    rw [apply_eq_E] at this
    simp only [apply_eq_E] at this
    exact this
  -- step 2: the DDH game
  have h2 : 2 * ddhGame g p (kwRed g p C hC A) true = a + b' := by
    have hb : ∀ x y z : ZMod p,
        ((PMF.uniformOfFintype Bool).bind fun b =>
          (kwRed g p C hC A (g ^ x.val) (g ^ y.val)
            (if b then g ^ z.val else g ^ (x * y).val)).bind fun b' =>
              PMF.pure (decide (b' = b))) true =
        2⁻¹ * Sm (g ^ y.val) (g ^ x.val) ((g ^ y.val) ^ x.val) +
          2⁻¹ * Sf (g ^ y.val) (g ^ x.val) (g ^ z.val) := by
      intro x y z
      rw [ddh_bool (fun b => kwRed g p C hC A (g ^ x.val) (g ^ y.val)
            (if b then g ^ z.val else g ^ (x * y).val))]
      simp only [kwRed, map_not_apply, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        if_false, if_true, Sm, Sf]
      rw [pw_mul g hg1, mul_comm y x]
    unfold ddhGame
    simp only [apply_eq_E, hb, E_add, E_mul_left, E_const]
    rw [mul_add, ← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
      one_mul, one_mul]
  -- step 3: probabilities sum to one
  have h3 : b + b' = 1 := by
    simp only [b, b', ← E_add, Sm, Sf, bool_sum, E_const]
  -- step 4: the random tuple
  have h4 : b ≤ (p : ℝ≥0∞)⁻¹ + κ := by
    calc b ≤ E U fun x => E U fun y => E U fun z =>
          (if z = y * x then 1 else 0) + κ := by
          refine E_mono _ fun x => E_mono _ fun y => E_mono _ fun z => ?_
          by_cases hz : z = y * x
          · rw [if_pos hz]
            exact le_trans (PMF.coe_le_one _ _) le_self_add
          · rw [if_neg hz, zero_add]
            refine KWCPPf.nonDH g p hg C hC qH qS A hA _ _ _ ?_
            rintro ⟨w, hX, hY⟩
            have hw : x = w := gpow_injective hg.orderOf_eq hX
            subst hw
            apply hz
            apply gpow_injective hg.orderOf_eq
            simp only
            rw [hY, pw_mul g hg1]
      _ = (p : ℝ≥0∞)⁻¹ + κ := by
          simp only [E_add, E_const]
          congr 1
          have : ∀ x y : ZMod p, (E U fun z => if z = y * x then (1 : ℝ≥0∞) else 0) =
              (p : ℝ≥0∞)⁻¹ := fun x y => E_indicator_eq (y * x)
          simp only [this, E_const]
  -- step 5: real arithmetic
  have hp0 : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast (NeZero.ne p)
  have hc0 : (C.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 hC).ne'
  have ha : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (E_le_one _ fun x => E_le_one _ fun y => PMF.coe_le_one _ _)
  have hb' : b' ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (h3 ▸ le_add_self)
  have hb : b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (h3 ▸ le_self_add)
  have hδe : δ = ((qS * (qH + qS) : ℕ) : ℝ≥0∞) / p := by simp only [δ]; push_cast; rfl
  have hδ : δ ≠ ⊤ := by rw [hδe]; exact ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hp0
  have hκ : κ ≠ ⊤ := ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hc0
  have hpi : (p : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hp0
  have r1 : (kwEUFAdv g p C hC A).toReal ≤ a.toReal + δ.toReal := by
    rw [← ENNReal.toReal_add ha hδ]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ha, hδ⟩) h1
  have r2 : 2 * (ddhGame g p (kwRed g p C hC A) true).toReal = a.toReal + b'.toReal := by
    rw [← ENNReal.toReal_add ha hb', ← h2, ENNReal.toReal_mul]; norm_num
  have r3 : b.toReal + b'.toReal = 1 := by
    rw [← ENNReal.toReal_add hb hb', h3]; rfl
  have r4 : b.toReal ≤ ((p : ℝ≥0∞)⁻¹).toReal + κ.toReal := by
    rw [← ENNReal.toReal_add hpi hκ]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hpi, hκ⟩) h4
  have eδ : δ.toReal = (qS * (qH + qS) : ℝ) / p := by
    rw [hδe, ENNReal.toReal_div]; push_cast; rfl
  have eκ : κ.toReal = (qH + 1 : ℝ) / C.card := by
    simp only [κ]; rw [ENNReal.toReal_div]; push_cast; rfl
  have ep : ((p : ℝ≥0∞)⁻¹).toReal = 1 / p := by
    rw [ENNReal.toReal_inv]; simp
  have habs := le_abs_self (2 * (ddhGame g p (kwRed g p C hC A) true).toReal - 1)
  unfold ddhAdv
  rw [eδ] at r1
  rw [ep, eκ] at r4
  linarith

end KWSecPf

open CityKW CryptologyCity

theorem solution {G : Type*} [Group G] [DecidableEq G] {M : Type*} [DecidableEq M]
    (g : G) (p : ℕ) [Fact p.Prime] (hg : IsCyclicGroupOfOrder g p) (C : Finset (ZMod p))
    (hC : C.Nonempty) (qH qS : ℕ) (A : KWForger G M p)
    (hA : ∀ h X Y, ∀ P ∈ (A h X Y).support, P.Within qH qS) :
    (kwEUFAdv g p C hC A).toReal ≤
      ddhAdv g p (kwRed g p C hC A) + (qS * (qH + qS) : ℝ) / p + 1 / p +
        (qH + 1 : ℝ) / C.card :=
  KWSecPf.security g p hg C hC qH qS A hA

