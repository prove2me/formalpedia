-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Casselman.exists_fin_coset_reps_of_isDom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:57:13.355965+00:00
-- url     : https://prove2.me/submissions/e85e2fb5-74e1-48bf-816f-0d864f96b793

import Mathlib
import Definitions.hex_f3.hex_52.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_IsJointGenEig
import Definitions.hex_45.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsMemInfConjOfIsDom
import Definitions.hex_67.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InterConjIsOpen
import Definitions.hex_2d.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactGroupFiniteCosetReps
import Definitions.hex_a4.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantCosetRepsUnipotent
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_67.hex_53.Thm_GlobalTheory_CompanionTheory_Casselman_exists_mem_inf_conj_of_isDom
import Theorems.hex_37.hex_ac.Thm_GlobalTheory_CompanionTheory_CosetReps_exists_fin_coset_reps
import Theorems.hex_84.hex_15.Thm_GlobalTheory_CompanionTheory_TopGroup_inter_conj_isOpen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep PositivityTheory.SphericalProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Casselman
namespace GlobalTheory.CompanionTheory.Casselman
theorem _root_.solution : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (D : PositivityTheory.SphericalProduct.CassData G), ∀ t : D.T, D.IsDom t → ∃ r : ℕ, 0 < r ∧ ∃ x : Fin r → G,
      (∀ i, x i ∈ D.J ⊓ D.N) ∧
        ∀ y ∈ D.J, ∃! i, (x i)⁻¹ * y ∈ D.J ⊓ D.J.map (MulAut.conj (t : G)).toMonoidHom := by
  intro G _ _ _ D t ht
  exact GlobalTheory.CompanionTheory.CosetReps.exists_fin_coset_reps G D.J
    (D.J ⊓ D.J.map (MulAut.conj (t : G)).toMonoidHom) (D.J ⊓ D.N)
    D.isCompact_J (GlobalTheory.CompanionTheory.TopGroup.inter_conj_isOpen G D.J D.isOpen_J (t : G)) inf_le_left inf_le_left
    (exists_mem_inf_conj_of_isDom G D t ht)
end GlobalTheory.CompanionTheory.Casselman
