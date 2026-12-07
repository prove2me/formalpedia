-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.HeightDict.ev_inclR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:48:52.435614+00:00
-- url     : https://prove2.me/submissions/35e347f9-df1c-4764-84b7-8e219d6b7eb5

import Definitions.hex_4a.hex_23.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_HeightLattices_IsModuleTopologyTens
import Definitions.hex_b1.hex_82.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_HeightLattices_FinAlg
import Definitions.hex_c9.hex_ea.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_HeightLattices_EvLatLatO
import Theorems.hex_2e.hex_b8.Thm_PositivityTheory_SiegelWeilFormula_HeightDict_ev_alg
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2b.hex_f4.Thm_GlobalTheory_LatticeAtPlace_ev_alg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KWhit PositivityTheory.SiegelWeilFormula.KWhit.Ht
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.HeightDict
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace PositivityTheory.SiegelWeilFormula.HeightDict
theorem _root_.solution (e : E) : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite,
    inclR (F := F) (v.adicCompletion F) e ∈ OE E v := by
  obtain ⟨y, hy0, hy⟩ := exists_integral_multiples ℤ ℚ ({e} : Finset E)
  have hyi : IsIntegral ℤ (y • e) := hy e (Finset.mem_singleton_self e)
  have hyF : (y : F) ≠ 0 := Int.cast_ne_zero.2 hy0
  filter_upwards [ev_alg (F := F) ((y : F)⁻¹)] with v hv
  refine AddSubgroup.subset_closure ⟨algebraMap F (v.adicCompletion F) ((y : F)⁻¹), hv, ⟨y • e, (mem_integralClosure_iff ℤ E).2 hyi⟩, ?_⟩
  show (1 : v.adicCompletion F) ⊗ₜ[F] e = algebraMap F (v.adicCompletion F) ((y : F)⁻¹) ⊗ₜ[F] (y • e)
  rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, ← Int.cast_smul_eq_zsmul F, smul_smul,
    inv_mul_cancel₀ hyF, one_smul]
end PositivityTheory.SiegelWeilFormula.HeightDict
