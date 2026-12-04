-- Prove2me | solution 1 for GlobalTheory.PstFaithful.exists_level_tensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:36:52.433649+00:00
-- url     : https://prove2.me/submissions/14c4293a-cbcc-44c3-a2c7-d297eefaf040

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_06.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResEqIff
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_49.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfWdMkPhiDPow
import Theorems.hex_9f.hex_dc.Thm_GlobalTheory_MemLoc_FrobLaws_exists_ext
import Theorems.hex_59.hex_a6.Thm_GlobalTheory_MemLoc_FrobLaws_exists_level
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial TensorProduct Module GlobalTheory.Pst
open GlobalTheory GlobalTheory.PstFaithful
variable {l : ℕ} [hl : Fact l.Prime] (LL : FinExt l)
namespace GlobalTheory.PstFaithful
theorem _root_.solution (r : ↥(MaximalUnramifiedExtension l) ⊗[ℚ_[l]] ↥LL.1) : ∃ m : ℕ, 0 < m ∧ ¬ l ∣ m ∧
    ∀ f : ↥(MaximalUnramifiedExtension l) →ₐ[ℚ_[l]] ↥(MaximalUnramifiedExtension l), (∀ c : ↥(MaximalUnramifiedExtension l), c ^ m = 1 → f c = c) →
      Algebra.TensorProduct.map f (AlgHom.id ℚ_[l] ↥LL.1) r = r := by
  induction r using TensorProduct.induction_on with
  | zero => exact ⟨1, one_pos, hl.out.not_dvd_one, fun f _ => map_zero _⟩
  | tmul c a =>
    obtain ⟨m, hm, hlm, H⟩ := MemLoc.FrobLaws.exists_level c.2
    refine ⟨m, hm, hlm, fun f hf => ?_⟩
    obtain ⟨g, hg⟩ := MemLoc.FrobLaws.exists_ext f
    have h := H g 1 fun ζ hζ => by
      let z : ↥(MaximalUnramifiedExtension l) := ⟨ζ, IntermediateField.subset_adjoin _ _ ⟨m, hm, hlm, hζ⟩⟩
      exact (hg z).trans (congrArg Subtype.val (hf z (Subtype.ext hζ)))
    have h' : f c = c := Subtype.ext ((hg c).symm.trans h)
    rw [Algebra.TensorProduct.map_tmul, h', AlgHom.id_apply]
  | add x y hx hy =>
    obtain ⟨m, hm, hlm, ha⟩ := hx
    obtain ⟨n, hn, hln, hb⟩ := hy
    refine ⟨m * n, Nat.mul_pos hm hn, fun hd => ((hl.out.dvd_mul).1 hd).elim hlm hln, fun f H => ?_⟩
    rw [map_add, ha f fun ζ hζ => H ζ (by rw [pow_mul, hζ, one_pow]),
      hb f fun ζ hζ => H ζ (by rw [mul_comm, pow_mul, hζ, one_pow])]
end GlobalTheory.PstFaithful
