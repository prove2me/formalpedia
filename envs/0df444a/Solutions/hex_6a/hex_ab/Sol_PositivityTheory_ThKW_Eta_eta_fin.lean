-- Prove2me | solution 1 for PositivityTheory.ThKW.Eta.eta_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:27:42.609905+00:00
-- url     : https://prove2.me/submissions/6084fb36-bd7b-44a9-ac45-ab73dee7adb0

import Definitions.hex_20.hex_ad.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_MemSEOfFin
import Definitions.hex_c4.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaCmType
import Definitions.hex_23.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankSmulMemAdelesFiniteMultipleOfTensorCongru
import Definitions.hex_a2.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenIntegralTensorAdeleMultiples
import Definitions.hex_f7.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegerOfAlgebraMapMemAdelesFiniteMultiple
import Definitions.hex_af.hex_e0.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_FixedOfMem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c6.hex_b4.Thm_GlobalTheory_IdeleNormChar_mem_normGroup_iff_everywhereNorm
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_94.hex_2d.Thm_GlobalTheory_T_finrank_smul_mem_adelesFiniteMultiple_of_tensorCongruence
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_66.hex_df.Thm_PositivityTheory_ThKW_Eta_CE_one
import Theorems.hex_81.hex_a8.Thm_PositivityTheory_ThKW_Eta_local_norm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Topology
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF Formalism.IndefR.LiftF
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.HeckeExtend GlobalTheory.HeckeExtend.AtInf GlobalTheory.SplitDetCharF
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.Eta
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace PositivityTheory.ThKW.Eta
theorem _root_.solution {σ : E →ₐ[F] E} {B : Base F E} (hB : B.IsGood σ) {η : (AF F ⊗[F] E)ˣ →* Circle} (hη : ResEtaF η 1)
    (a : (AF F)ˣ) (h1 : (idFF F E a : AF F ⊗[F] E) ∈ SE F E) (h2 : (idFF F E a⁻¹ : AF F ⊗[F] E) ∈ SE F E) :
    η (idFF F E (finU F (sndU F a))) = 1 := by
  haveI : Algebra.IsQuadraticExtension F E := { finrank_eq_two' := hB.cm.2.2.1 }
  have hint : ∀ t : AF F, algebraMap (AF F) (AF F ⊗[F] E) t ∈ SE F E → ∀ v : HeightOneSpectrum (𝓞 F),
      2 * t.2 v ∈ v.adicCompletionIntegers F := by
    intro t ht v
    have := GlobalTheory.T.finrank_smul_mem_adelesFiniteMultiple_of_tensorCongruence F E 1 t (CE_one ht)
    rw [hB.cm.2.2.1] at this
    obtain ⟨c, hc, e⟩ := this
    have e2 : evalV F v (2 • t.2) = evalV F v (1 • c) := congrArg (evalV F v) e
    rw [one_smul, map_nsmul, nsmul_eq_mul, Nat.cast_ofNat] at e2
    have e3 : 2 * t.2 v = c v := e2
    rw [e3]
    exact hc v
  have hn : finU F (sndU F a) ∈ GlobalTheory.QuadSymbol.normGroup F E (AF F) := by
    refine (GlobalTheory.IdeleNormChar.mem_normGroup_iff_everywhereNorm E _).2 ⟨fun v => ?_, fun w => ?_⟩
    · exact local_norm hB v _ (hint _ h1 v) (hint _ h2 v)
    · have : GlobalTheory.IdeleNormChar.infComp (finU F (sndU F a)) w = 1 := Units.ext rfl
      rw [this]
      exact one_mem _
  obtain ⟨x, hx⟩ := hn
  obtain ⟨⟨η₀, h0⟩, h⟩ := hη
  rw [h η₀ h0, ← hx, h0.2.2.1 x, one_pow]
end PositivityTheory.ThKW.Eta
