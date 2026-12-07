-- Prove2me | solution 1 for CityEDL.edl_extract
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-04T22:27:01.906094+00:00
-- url     : https://prove2.me/submissions/ff03d6a3-316f-4a6e-9888-f9fe74c242f4

import Mathlib
import Definitions.hex_94.hex_83.Def_CityEDL

open scoped ENNReal
open CityEDL CityKW CryptologyCity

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

theorem solution {G : Type*} [Group G] [DecidableEq G] {M : Type*} [DecidableEq M] {R : Type*}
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
