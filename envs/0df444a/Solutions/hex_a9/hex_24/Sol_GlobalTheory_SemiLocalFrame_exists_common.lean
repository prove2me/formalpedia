-- Prove2me | solution 1 for GlobalTheory.SemiLocalFrame.exists_common
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:08:43.680155+00:00
-- url     : https://prove2.me/submissions/99f1c4f6-1da7-475d-a49d-c439cbbef148

import Mathlib
import Definitions.hex_42.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OverLatticeIffSelfDualOverBase
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_45.hex_51.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemIffForallMemLocalizeRingOfIntegers
import Definitions.hex_e6.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsPrincipalIdealRingSemiLoc
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.LocalLattice
noncomputable section
open GlobalTheory GlobalTheory.SemiLocalFrame
variable {F : Type} [Field F] [NumberField F] (E : Type) [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))
variable {E}
namespace GlobalTheory.SemiLocalFrame
theorem _root_.solution {ι : Type*} [Finite ι] {V : Type*} [AddCommGroup V] [Module (𝓞 E) V]
    (N : Submodule (𝓞 E) V) (x : ι → V)
    (h : ∀ i, ∃ s ∉ v.asIdeal, algebraMap (𝓞 F) (𝓞 E) s • x i ∈ N) :
    ∃ s ∉ v.asIdeal, ∀ i, algebraMap (𝓞 F) (𝓞 E) s • x i ∈ N := by
  classical
  haveI := Fintype.ofFinite ι
  choose s hs h using h
  refine ⟨∏ i, s i, (prod_mem (S := v.asIdeal.primeCompl) fun i _ => hs i), fun i => ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), map_mul, mul_smul]
  exact N.smul_mem _ (h i)
end GlobalTheory.SemiLocalFrame
