-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SiegelND.DxN.dx_splitN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:42:16.115252+00:00
-- url     : https://prove2.me/submissions/183d57d7-b675-4440-9fc5-58c82722255c

import Mathlib
import Definitions.hex_52.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitHermOfDet
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_5c.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsLocalApproximateIdentity
import Definitions.hex_e0.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SelfDualTransport
import Definitions.hex_38.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicMeasureEulerProductDecomposition
import Theorems.hex_c8.hex_6d.Thm_P2M_GlobalTheory_CompanionTheory_SiegelND_DxN_dx_splitN__22f2d3ce413e
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_39.hex_91.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_DxEuler_coordW_congr_927b234316c3
import Theorems.hex_51.hex_6a.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_DxEuler_std_transfer_bebf087bd5bb
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.DxN
open NumberField IsDedekindDomain MeasureTheory HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.BB
open GlobalTheory.CompanionTheory.Hypotheses₂.OneV.DxEuler
open scoped TensorProduct ENNReal NNReal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.CompanionTheory.SiegelND.DxN
theorem _root_.solution (σ : E →ₐ[F] E) (hCM : IsCMExt F E σ) (M : ℕ) (J : Matrix (Fin M) (Fin M) E) (hJ : IsHermND σ J)
    (ψ : AddChar (AF F) ℂ) (hψ : IsCharAF F ψ) (n : ℕ) (dx : Measure (Fin n → Fin M → AF F ⊗[F] E))
    (hdx : SdW F E σ M J (AF F) ψ n dx)
    {d : ℕ} (b : Module.Basis (Fin d) F E) (laminf : Measure (Ainf F)) (hinf : IsStdInf laminf)
    (lf : Measure (Af F)) (hlf : lf.IsAddHaarMeasure) (h1 : lf {x | ∀ v, x v ∈ v.adicCompletionIntegers F} = 1) :
    MeasurePreserving (fun X : Fin n → Fin M → AF F ⊗[F] E => (projInf X, projFin X)) dx
      ((coordW (Ainf F) b laminf n M).prod (coordW (Af F) b lf n M)) := by
  have hm : GroundTheory.Global.measurableSpace_infiniteAdeleRing F = (measAinf : MeasurableSpace (Ainf F)) :=
    (GroundTheory.Global.borelSpace_infiniteAdeleRing F).measurable_eq
  obtain ⟨l, hl, hH, D, hD, hD1⟩ := @std_transfer F _ _ laminf hinf (GroundTheory.Global.measurableSpace_infiniteAdeleRing F) hm
  have h := dx_splitN' σ hCM M J hJ ψ hψ n dx hdx b l hH D hD hD1 lf hlf h1
  rw [coordW_congr hm l laminf hl b n M] at h
  exact h
end GlobalTheory.CompanionTheory.SiegelND.DxN
