-- Prove2me | solution 1 for GlobalTheory.AdelicU.exists_zsmul_mem_of_isLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:17:50.186791+00:00
-- url     : https://prove2.me/submissions/0121c99b-7f9d-40fb-b43f-aca680497f53

import Mathlib
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_57.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsZsmulMemLattice
import Definitions.hex_aa.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingleMemLatLoc
import Definitions.hex_88.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingleMemLocalLatticeCompletion
import Theorems.hex_4a.hex_28.Thm_GlobalTheory_LatticeIntegerMultiple_exists_zsmul_mem_lattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain GlobalTheory.AdelicU Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory GlobalTheory.AdelicU
namespace GlobalTheory.AdelicU
theorem _root_.solution {E : Type} [Field E] [NumberField E] {n : ℕ}
    (L : Submodule (𝓞 E) (Fin n → E)) [Submodule.IsLattice E L] (x : Fin n → E) :
    ∃ m : ℤ, m ≠ 0 ∧ m • x ∈ L := by
  first
  | exact @_root_.GlobalTheory.LatticeIntegerMultiple.exists_zsmul_mem_lattice
  | exact _root_.GlobalTheory.LatticeIntegerMultiple.exists_zsmul_mem_lattice
  | (apply _root_.GlobalTheory.LatticeIntegerMultiple.exists_zsmul_mem_lattice <;> assumption)
  | (intros; apply _root_.GlobalTheory.LatticeIntegerMultiple.exists_zsmul_mem_lattice <;> assumption)
  | (intros; apply @_root_.GlobalTheory.LatticeIntegerMultiple.exists_zsmul_mem_lattice <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.LatticeIntegerMultiple.exists_zsmul_mem_lattice ..)
end GlobalTheory.AdelicU
