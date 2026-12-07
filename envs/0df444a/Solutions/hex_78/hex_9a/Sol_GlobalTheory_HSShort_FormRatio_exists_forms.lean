-- Prove2me | solution 1 for GlobalTheory.HSShort.FormRatio.exists_forms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T19:01:20.812015+00:00
-- url     : https://prove2.me/submissions/523cd79c-418a-459f-83ac-2fa5920ad59d

import Mathlib
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_d8.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomogeneousFormsQuotientBirationalSystem
import Theorems.hex_e0.hex_fb.Thm_GlobalTheory_HSShort_FormRatio_exists_forms_of_mem_closure
import Theorems.hex_c5.hex_75.Thm_GlobalTheory_HSShort_FormRatio_eq_zero_of_valR_generic
import Theorems.hex_0b.hex_73.Thm_GlobalTheory_Adelic_LinSys_baseHom_ptOver
import Theorems.hex_73.hex_37.Thm_GlobalTheory_Adelic_LinSys_exists_frame_change
import Theorems.hex_0c.hex_dd.Thm_GlobalTheory_Adelic_LinSys_mem_chartAt
import Theorems.hex_3e.hex_98.Thm_GlobalTheory_Adelic_LinSys_powVal_form
import Theorems.hex_3a.hex_55.Thm_GlobalTheory_Adelic_le_iff_ptOf_mem
import Theorems.hex_52.hex_84.Thm_GlobalTheory_Adelic_ptOf_resPt
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_88.hex_21.Thm_GlobalTheory_Points_valR_add
import Theorems.hex_b4.hex_79.Thm_GlobalTheory_Points_valR_neg
import Theorems.hex_d1.hex_10.Thm_GlobalTheory_Points_valR_zero
import Theorems.hex_56.hex_6a.Thm_P2M_GlobalTheory_Adelic_LinSys_eval__coords_eq_zero_70e9d15766ff
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.HSShort GlobalTheory.HSShort.FormRatio
open MvPolynomial CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Adelic GlobalTheory.Points GlobalTheory.Twist
namespace GlobalTheory.HSShort.FormRatio
theorem _root_.solution (F : Type) [Field F] (S : LinSys F) (hS : S.IsVariety) (_ : S.BasePointFree)
    (hb : S.Birational) (W : S.Y.Opens) (a : Γ(S.Y, W)) :
    ∃ (d : ℕ) (P Q : MvPolynomial (Fin S.N) F), P.IsHomogeneous d ∧ Q.IsHomogeneous d ∧ Q ∉ S.imageIdeal ∧
      (a ≠ 0 → P ∉ S.imageIdeal) ∧ ∀ (K : Type) [Field K] [Algebra F K] (x : S.Pt K), ptOf x.1 ∈ W →
        valR x.1 W a * aeval (S.coords x.1) Q = aeval (S.coords x.1) P := by
  have := hS.isIntegral
  obtain ⟨η, hη, hr⟩ := hb
  obtain ⟨d, P, Q, hP, hQ, h1, h2⟩ := exists_forms_of_mem_closure (S.baseHom (resPt η)) (S.coords (resPt η))
    (r := valR (resPt η) W a) (hr.ge (Subfield.mem_top _))
  refine ⟨d, P, Q, hP, hQ, fun h => h1 (S.eval₂_coords_eq_zero _ h), fun ha h => ?_, fun K _ _ x hx => ?_⟩
  · rw [S.eval₂_coords_eq_zero _ h] at h2
    exact ha (eq_zero_of_valR_generic hη a ((mul_eq_zero.1 h2).resolve_right h1))
  · set j := S.chartAt (ptOf x.1)
    have hxV : ptOf x.1 ∈ W ⊓ S.L.U j := ⟨hx, S.mem_chartAt _⟩
    have hηV : ptOf (resPt η) ∈ W ⊓ S.L.U j := by
      rw [ptOf_resPt]
      exact (hη.mem_open_set_iff (W ⊓ S.L.U j).isOpen).2 ⟨_, trivial, hxV⟩
    let f : Γ(S.Y, W ⊓ S.L.U j) :=
      (S.Y.presheaf.map (homOfLE inf_le_left).op).hom a *
        (S.Y.presheaf.map (homOfLE inf_le_right).op).hom (zfun (S.form hQ) j) +
        -(S.Y.presheaf.map (homOfLE inf_le_right).op).hom (zfun (S.form hP) j)
    have hf : ∀ {Ω : Type} [Field Ω] (z : Sp Ω ⟶ S.Y), ptOf z ∈ W ⊓ S.L.U j → valR z _ f =
        valR z W a * valR z _ (zfun (S.form hQ) j) - valR z _ (zfun (S.form hP) j) := fun z hz => by
      have h := (le_iff_ptOf_mem z _).2 hz
      rw [valR_add z _ h, valR_neg z _ h, valR_mul z _ h, valR_res z _ h, valR_res z _ h, valR_res z _ h,
        sub_eq_add_neg]
    have hf0 : f = 0 := by
      obtain ⟨c, -, -, hc⟩ := S.exists_frame_change (resPt η) j hηV.2
      refine eq_zero_of_valR_generic hη f ?_
      rw [hf _ hηV, hc, hc, S.powVal_form, S.powVal_form, ← h2]
      ring
    have h3 := hf x.1 hxV
    rw [hf0, valR_zero _ _ ((le_iff_ptOf_mem _ _).2 hxV), eq_comm, sub_eq_zero] at h3
    have e : ∀ {g : MvPolynomial (Fin S.N) F} (hg : g.IsHomogeneous d),
        valR x.1 _ (zfun (S.form hg) j) = aeval (S.coords x.1) g := fun hg =>
      (S.powVal_form x.1 hg).trans (by rw [LinSys.baseHom_ptOver, aeval_def])
    rwa [e, e] at h3
end GlobalTheory.HSShort.FormRatio
