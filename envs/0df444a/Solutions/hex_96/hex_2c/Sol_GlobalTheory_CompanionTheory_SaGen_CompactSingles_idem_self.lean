-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SaGen.CompactSingles.idem_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:24:08.88757+00:00
-- url     : https://prove2.me/submissions/480765a3-aa10-416f-9045-42f7fdf11f31

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_fc.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjMemSupp
import Definitions.hex_2c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlaneStrongApproxProduct
import Definitions.hex_47.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactSpecialUnitarySupport
import Theorems.hex_9b.hex_c2.Thm_GlobalTheory_CompanionTheory_SaGen_CompactSingles_place_ext
import Theorems.hex_55.hex_f0.Thm_GlobalTheory_CompanionTheory_SaGen_CompactSingles_fst_mul
import Theorems.hex_75.hex_6b.Thm_GlobalTheory_CompanionTheory_SaGen_CompactSingles_snd_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.CompactSingles
open GlobalTheory.CompanionTheory.StrongApproxSub GlobalTheory.CompanionTheory.Sa2Prod
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.SaGen.CompactSingles
theorem _root_.solution {S₁ : Finset (InfinitePlace F)} {S₂ : Finset (HeightOneSpectrum (𝓞 F))} {a : AF F}
    (h : IsPlacesIdem S₁ S₂ a) : a * a = a := by
  refine place_ext (fun w => ?_) (fun v => ?_)
  · rw [fst_mul]
    by_cases hw : w ∈ S₁
    · rw [h.1 w hw, one_mul]
    · rw [h.2.1 w hw, zero_mul]
  · rw [snd_mul]
    by_cases hv : v ∈ S₂
    · rw [h.2.2.1 v hv, one_mul]
    · rw [h.2.2.2 v hv, zero_mul]
end GlobalTheory.CompanionTheory.SaGen.CompactSingles
