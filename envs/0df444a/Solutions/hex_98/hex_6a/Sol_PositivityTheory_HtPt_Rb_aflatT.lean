-- Prove2me | solution 1 for PositivityTheory.HtPt.Rb.aflatT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:37:47.332914+00:00
-- url     : https://prove2.me/submissions/971a0f09-4a30-4382-98a2-94a63d21a375

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_8d.hex_a5.Def_ReciprocityTheory_DualLattices_EigenLengthProductStatementHolds
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_14.hex_25.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ComapFgOfValuationRing
import Definitions.hex_20.hex_f7.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RbProj
import Definitions.hex_68.hex_fd.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RbTriang
import Definitions.hex_b7.hex_b2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RbAflat
import Theorems.hex_47.hex_1a.Thm_PositivityTheory_HtPt_Rb_mem_afLatT
import Theorems.hex_44.hex_a4.Thm_PositivityTheory_HtPt_Rb_Phi_apply
import Theorems.hex_1c.hex_90.Thm_PositivityTheory_HtPt_Rb_Phi_basis
import Theorems.hex_ec.hex_0d.Thm_PositivityTheory_HtPt_Rb_Phi_eigen
import Theorems.hex_55.hex_e7.Thm_PositivityTheory_HtPt_Rb_Phi_flag
import Theorems.hex_9a.hex_1d.Thm_PositivityTheory_HtPt_Rb_mem_afLatT_of_p
import Theorems.hex_1c.hex_83.Thm_PositivityTheory_HtPt_Rb_Phi_mem_linFun
import Theorems.hex_8a.hex_4a.Thm_PositivityTheory_HtPt_Rb_pFun_le_addFun
import Theorems.hex_02.hex_39.Thm_PositivityTheory_HtPt_Rb_sup_stable
import Theorems.hex_91.hex_09.Thm_PositivityTheory_HtPt_Rb_cut_supp
import Theorems.hex_ed.hex_ae.Thm_PositivityTheory_HtPt_Rb_proj_Phi
import Theorems.hex_59.hex_c6.Thm_PositivityTheory_HtPt_Rb_exists_Phi
import Theorems.hex_2c.hex_2a.Thm_GlobalTheory_CompanionTheory_Ar_GR_comap_fg_of_valuationRing
import Theorems.hex_96.hex_95.Thm_PositivityTheory_HtPt_Rb_exists_inv_card
import Theorems.hex_33.hex_d7.Thm_PositivityTheory_HtPt_Rb_fund_pow_inj
import Theorems.hex_78.hex_bd.Thm_PositivityTheory_HtPt_Rb_inv_mul_apply
import Theorems.hex_d7.hex_46.Thm_PositivityTheory_HtPt_Rb_mem_pFun
import Theorems.hex_0b.hex_a6.Thm_PositivityTheory_HtPt_Rb_mem_pInt_iff
import Theorems.hex_fd.hex_1f.Thm_PositivityTheory_HtPt_Rb_projL_apply
import Theorems.hex_3f.hex_02.Thm_PositivityTheory_HtPt_Rb_proj_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rb
namespace PositivityTheory.HtPt.Rb
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (R : Type) [CommRing R] [Algebra R C], v.Integers R → v (p : C) < 1 → ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F p] (f : ℕ), Fintype.card F = p ^ f → ∀ (N : Type) [AddCommGroup N] [Module F N] [Fintype N] [DecidableEq N] (AA : HopfOrder (C := C) R N), FStable F AA.carrier → ∀ σ : MulChar F R, IsFund p σ → ∀ (n : ℕ) (b : Module.Basis (Fin n) F N), (afLatT p f b σ AA.carrier).FG ∧ Nonempty (AFQuot p AA.carrier ≃ₗ[R] ((Fin n × Fin f → R) ⧸ afLatT p f b σ AA.carrier)) ∧ (∀ l ∈ afLatT p f b σ AA.carrier, ∀ s : Fin f, (fun j => if j.2 = s then l j else 0) ∈ afLatT p f b σ AA.carrier) ∧ ∀ (i : Fin n) (s : Fin f) (c : R), c ∈ idealD p AA.carrier (flagSub b i) (b i) (σ ^ p ^ (s : ℕ)) ↔ ∃ l ∈ afLatT p f b σ AA.carrier, (∀ j, j.2 ≠ s → l j = 0) ∧ (∀ j, j < i → l (j, s) = 0) ∧ l (i, s) = c := by
  intro p _ C _ _ _ v R _ _ hv hp F _ _ _ _ f hc N _ _ _ _ AA hst σ hσ n b
  haveI : IsDomain R := hv.hom_inj.isDomain
  haveI : ValuationRing R := ValuationRing.of_integers v hv
  obtain ⟨h0, w, hw⟩ := exists_inv_card hv hp hc
  have hinj := hv.hom_inj
  have hdist := fund_pow_inj p v R hv hp F f hc σ hσ
  have hgrade : ∀ l ∈ afLatT p f b σ AA.carrier, ∀ s : Fin f,
      cut s l ∈ afLatT p f b σ AA.carrier := by
    intro l hl s
    rw [mem_afLatT, ← proj_Phi h0 hdist]
    exact proj_mem hw _ _ _ (sup_stable hst (mem_afLatT.1 hl))
  have haf : ∀ l ∈ afLatT p f b σ AA.carrier,
      ∃ g ∈ afFun p AA.carrier, g - Phi C p f b σ l ∈ pFun R p N := by
    intro l hl
    obtain ⟨g, hg, h, hh, e⟩ := Submodule.mem_sup.1 (mem_afLatT.1 hl)
    refine ⟨g, ⟨hg, ?_⟩, ?_⟩
    · rw [eq_sub_of_add_eq e]
      exact Submodule.sub_mem _ (Phi_mem_linFun hinj hσ l).2 (pFun_le_addFun hh)
    · rw [← e]
      simpa using Submodule.neg_mem _ hh
  refine ⟨?_, ?_, hgrade, fun i s c => ⟨?_, ?_⟩⟩
  · let ι : (N → R) →ₗ[R] (N → C) := (Algebra.linearMap R C).compLeft N
    have hι : Function.Injective ι := fun x y h => funext fun k => hinj (congrFun h k)
    let Φ : (Fin n × Fin f → R) →ₗ[R] (N → R) := Fintype.linearCombination R
      fun (j : Fin n × Fin f) (x : N) => (σ ^ p ^ (j.2 : ℕ)) (b.repr x j.1)
    have hΦ : Phi C p f b σ = ι ∘ₗ Φ := by
      refine LinearMap.ext fun l => funext fun x => ?_
      rw [Phi_apply]
      simp [ι, Φ, Fintype.linearCombination_apply, Finset.sum_apply]
    have hfg : (AA.carrier ⊔ pFun R p N).FG := by
      refine Submodule.FG.sup ?_ (Submodule.fg_pi fun _ => Submodule.fg_span_singleton _)
      obtain ⟨B, -, hB⟩ := AA.lat
      rw [hB]
      exact Submodule.fg_span (Set.finite_range _)
    have hle : AA.carrier ⊔ pFun R p N ≤ LinearMap.range ι := by
      have hint : intFun R N ≤ LinearMap.range ι := by
        intro g hg
        choose r hr using hg
        exact ⟨r, funext hr⟩
      refine le_trans (sup_le AA.le_int fun g hg x => ?_) hint
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (mem_pFun.1 hg x)
      exact ⟨c * p, by rw [← hc, Algebra.smul_def, map_mul, map_natCast]⟩
    have h1 : ((AA.carrier ⊔ pFun R p N).comap ι).FG :=
      Submodule.fg_of_fg_map_injective ι hι (by rw [Submodule.map_comap_eq_self hle]; exact hfg)
    have h2 := comap_fg_of_valuationRing R _ _ Φ _ h1
    rw [← Submodule.comap_comp, ← hΦ] at h2
    exact h2
  · let Φ : (Fin n × Fin f → R) →ₗ[R] linFun (C := C) R p N :=
      (Phi C p f b σ).codRestrict _ (Phi_mem_linFun hinj hσ)
    let θ : (Fin n × Fin f → R) →ₗ[R] AFQuot p AA.carrier := Submodule.mkQ _ ∘ₗ Φ
    have hsurj : Function.Surjective θ := by
      intro q
      obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨l, hl⟩ := exists_Phi p hv hp hc hσ b g.2
      refine ⟨l, ((Submodule.Quotient.eq _).2 ?_).symm⟩
      exact Submodule.mem_sup_right hl
    have hker : LinearMap.ker θ = afLatT p f b σ AA.carrier := by
      ext l
      have : l ∈ LinearMap.ker θ ↔ Phi C p f b σ l ∈ afFun p AA.carrier ⊔ pFun R p N :=
        Submodule.Quotient.mk_eq_zero _
      rw [this]
      constructor
      · intro h
        have hle : afFun p AA.carrier ⊔ pFun R p N ≤ AA.carrier ⊔ pFun R p N :=
          sup_le_sup_right (fun _ hx => hx.1) _
        exact mem_afLatT.2 (hle h)
      · intro h
        obtain ⟨g, hg, hh⟩ := haf l h
        have := Submodule.sub_mem _ (Submodule.mem_sup_left (T := pFun R p N) hg)
          (Submodule.mem_sup_right hh)
        simpa using this
    exact ⟨(θ.quotKerEquivOfSurjective hsurj).symm.trans (Submodule.quotEquivOfEq _ _ hker)⟩
  · rintro ⟨g, hg, h1, h2, h3⟩
    obtain ⟨l, hl⟩ := exists_Phi p hv hp hc hσ b (g := g) ⟨AA.le_int hg.1, hg.2⟩
    have hlL : l ∈ afLatT p f b σ AA.carrier := by
      have := Submodule.sub_mem _ (Submodule.mem_sup_left (T := pFun R p N) hg.1)
        (Submodule.mem_sup_right hl)
      rw [mem_afLatT]
      simpa using this
    have e1 : proj (σ ^ p ^ (s : ℕ)) g - Phi C p f b σ (cut s l) ∈ pFun R p N := by
      rw [← proj_Phi h0 hdist, ← projL_apply, ← projL_apply, ← map_sub]
      exact proj_mem hw _ _ _ fun a => mem_pFun.2 fun x => mem_pFun.1 hl _
    have e2 : proj (σ ^ p ^ (s : ℕ)) g - g ∈ pFun R p N := by
      rw [mem_pFun]
      intro x
      have := Submodule.smul_mem _ w (Submodule.sum_mem _ (t := Finset.univ) fun (a : Fˣ) _ =>
        Submodule.smul_mem _ ((σ ^ p ^ (s : ℕ))⁻¹ (a : F)) (h1 a x))
      convert this using 1
      simp only [Algebra.smul_def, mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← map_mul,
        inv_mul_apply, hw, Pi.sub_apply, proj]
      simp [h0]
    have e3 : ∀ j, g (b j) - algebraMap R C (l (j, s)) ∈ pInt (C := C) R p := by
      intro j
      have := mem_pFun.1 (Submodule.sub_mem _ e1 e2) (b j)
      simp only [Pi.sub_apply, Phi_basis _ s (cut_supp s l)] at this
      simpa [cut] using this
    let l2 : Fin n × Fin f → R := fun j =>
      if j.2 = s then (if j.1 < i then 0 else if j.1 = i then c else l j) else 0
    refine ⟨l2, ?_, fun j hj => if_neg hj, fun j hj => by simp [l2, hj], by simp [l2]⟩
    have e4 : cut s l - l2 ∈ afLatT p f b σ AA.carrier := by
      refine mem_afLatT_of_p hinj _ _ ?_
      rintro ⟨j, t⟩
      by_cases ht : t = s
      · subst ht
        by_cases hj : j < i
        · have := Submodule.sub_mem _
            (h2 (b j) (Submodule.subset_span ⟨j, hj, rfl⟩)) (e3 j)
          rw [← mem_pInt_iff hinj]
          simpa [cut, l2, hj] using this
        · by_cases hji : j = i
          · subst hji
            have := Submodule.sub_mem _ h3 (e3 j)
            rw [← mem_pInt_iff hinj]
            simpa [cut, l2] using this
          · simp [cut, l2, hj, hji]
      · simp [cut, l2, ht]
    simpa using Submodule.sub_mem _ (hgrade l hlL s) e4
  · rintro ⟨l, hl, hs, hlow, rfl⟩
    obtain ⟨g, hg, hh⟩ := haf l hl
    rw [mem_pFun] at hh
    refine ⟨g, hg, fun a x => ?_, fun k hk => ?_, ?_⟩
    · have := Submodule.sub_mem _ (hh (a • x))
        (Submodule.smul_mem _ ((σ ^ p ^ (s : ℕ)) a) (hh x))
      convert this using 1
      simp only [Pi.sub_apply, Phi_eigen l s hs, Algebra.smul_def]
      ring
    · have := hh k
      rw [Pi.sub_apply, Phi_flag l i ?_ k hk, sub_zero] at this
      · exact this
      · rintro ⟨j, t⟩ hj
        by_cases ht : t = s
        · subst ht
          exact hlow j hj
        · exact hs _ ht
    · have := hh (b i)
      rwa [Pi.sub_apply, Phi_basis l s hs] at this
end PositivityTheory.HtPt.Rb
