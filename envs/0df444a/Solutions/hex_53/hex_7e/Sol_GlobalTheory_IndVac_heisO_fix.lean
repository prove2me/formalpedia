-- Prove2me | solution 1 for GlobalTheory.IndVac.heisO_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:52:22.218054+00:00
-- url     : https://prove2.me/submissions/1a22a9f8-aea5-4cb5-8522-d249f064f8ec

import Mathlib
import Definitions.hex_73.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThPDatumEq
import Definitions.hex_e5.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SelfDualCLatP
import Definitions.hex_3b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNsmulIntMemLatO
import Definitions.hex_2c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLowestKTypeFockMapThetaVectors
import Definitions.hex_5a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsFockVacAtOfIsThetaAt
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_99.hex_87.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PlaceModelIndicatorThetaFockLatticeVacuum
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_be.hex_d8.Thm_GlobalTheory_PlaceModel_heisL_comm
import Theorems.hex_6b.hex_08.Thm_GlobalTheory_PlaceVec_placeModel_unique
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.IndVac
variable {D : D7} {S T : HSp D}
namespace GlobalTheory.IndVac
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1))
    {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
    (hS : IsSelfDualC S ΛS) (hT : IsSelfDualC T ΛT) {a : AE D} (ha : a * a = a) (hinf : infPart D a = 0)
    {f₀ : WO S T → ℂ} {Tm : (WO S T → ℂ) →ₗ[ℂ] (WO S T → ℂ)}
    (hTm : IsPlaceModel ψ (symplO S T) (heisO ψ S T) a (latO S T ΛS ΛT fun _ => True) 1 f₀ Tm)
    (r : WO S T) (hr0 : heisO ψ S T r f₀ = f₀) (hx : ∀ x, IsHalf a x → symplO S T r x = 0)
    (hy : ∀ y, IsHalf (cA D a) y → symplO S T r y = 0)
    {Φ : WO S T → ℂ} (hΦ : IsSBHalf a (latO S T ΛS ΛT fun _ => True) Φ) : heisO ψ S T r (Tm Φ) = Tm Φ := by
  have hc : ∀ w, symplO S T r w = 0 → ∀ g, heisO ψ S T r (heisO ψ S T w g) = heisO ψ S T w (heisO ψ S T r g) :=
    fun w hw g => by
      have := GlobalTheory.PlaceModel.heisL_comm S T ψ r w g
      rw [hw, AddChar.map_zero_eq_one, one_smul] at this
      exact this
  have h' : IsPlaceModel ψ (symplO S T) (heisO ψ S T) a (latO S T ΛS ΛT fun _ => True) 1 f₀
      ((GlobalTheory.PlaceModel.heisL S T ψ r).comp Tm) :=
    { trans := fun Φ hΦ x hxa => by
        change heisO ψ S T r (Tm _) = heisO ψ S T x (heisO ψ S T r (Tm Φ))
        rw [hTm.trans Φ hΦ x hxa, hc x (hx x hxa)]
      modul := fun Φ hΦ y hya => by
        change heisO ψ S T r (Tm _) = heisO ψ S T y (heisO ψ S T r (Tm Φ))
        rw [hTm.modul Φ hΦ y hya, hc y (hy y hya)]
      vac := by
        change heisO ψ S T r (Tm _) = f₀
        rw [hTm.vac, hr0] }
  exact GlobalTheory.PlaceVec.placeModel_unique hψ hS hT ha hinf h' hTm hΦ
end GlobalTheory.IndVac
