-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mIdealOver_oneBlock_eq_f05b7ca208a1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:46:04.011924+00:00
-- url     : https://prove2.me/submissions/4b8d1d98-6a1e-47f8-a2b4-e2085d07e4d0

import Mathlib
import Definitions.hex_31.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_OneBlockPnPt
import Definitions.hex_d3.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemMIdealOverIff
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
import Definitions.hex_7f.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPointDegreePos
import Definitions.hex_cf.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MIdealOverOneBlockEq
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_45.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FiltrationHilbSum_comp_apply_c807c9273bfc
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
import Theorems.hex_c3.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_cone_eq_619a623144ca
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mConeMapOver mIdealOver chartRingOver)
noncomputable section
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution {S : Type} [CommRing S] {Ω' : Type} [Field Ω'] [Algebra S Ω'] {N : ℕ}
    (z : Fin (N + 1) → Ω') :
    mIdealOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock z) =
      (Kleiman.primeOf (S := S) z).comap (Kleiman.oneBlock (S := S) (N := N)) := by
  have hcomp : ((Polynomial.aeval (X () : MvPolynomial Unit Ω')).restrictScalars S).comp
      ((Kleiman.cone (S := S) z).comp (Kleiman.oneBlock (S := S) (N := N))) =
        mConeMapOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock z) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨⟨⟩, i⟩
    simp [mConeMapOver, Kleiman.cone_eq, Kleiman.coneGen, Kleiman.oneBlock, IndefiniteRowSideFullHecke.Kleiman2.oneBlock]
  have hinj : Function.Injective (Polynomial.aeval (R := Ω') (X () : MvPolynomial Unit Ω')) := by
    have hid : (aeval (fun _ : Unit => (Polynomial.X : Polynomial Ω'))).comp
        (Polynomial.aeval (R := Ω') (X () : MvPolynomial Unit Ω')) = AlgHom.id Ω' (Polynomial Ω') :=
      Polynomial.algHom_ext (by simp)
    exact Function.LeftInverse.injective (g := aeval (fun _ : Unit => (Polynomial.X : Polynomial Ω'))) fun q => by
      have h := AlgHom.congr_fun hid q
      rwa [AlgHom.comp_apply, AlgHom.id_apply] at h
  ext f
  rw [Ideal.mem_comap, Kleiman.primeOf_eq, RingHom.mem_ker]
  change mConeMapOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock z) f = 0 ↔ _
  rw [← hcomp, AlgHom.comp_apply, AlgHom.restrictScalars_apply, map_eq_zero_iff _ hinj, AlgHom.comp_apply]
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
