-- Prove2me | solution 2 for GlobalTheory.T.adapted_plane_complement_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T20:44:19.525613+00:00
-- url     : https://prove2.me/submissions/5cf15e6f-cd1d-4e02-a6bd-111c669c3e6a

import Mathlib
import Definitions.hex_df.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneComplementLattice
import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_6a.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneComplementLatticeStatement
import Theorems.hex_32.hex_c2.Thm_GlobalTheory_isLattice_complement_of_adapted_plane


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E), B.IsGood σ → ∀ (n n₁ : ℕ) (W : Spc F E n) (W₁ : Spc F E n₁) (H : Plane E n n₁) (i₀ i₁ r s : ℕ),
    W.IsSkew σ B r s → H.IsAdapted σ B W W₁ i₀ i₁ → ∀ P : Matrix (Fin n₁) (Fin n) E, P * H.ι = 1 → W₁.L.IsLattice E := by
  first | exact @GlobalTheory.isLattice_complement_of_adapted_plane | exact GlobalTheory.isLattice_complement_of_adapted_plane | (intros; apply GlobalTheory.isLattice_complement_of_adapted_plane <;> assumption)
end _root_.GlobalTheory.T
