-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AlmostFinite.AN.of_fg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:53:29.859291+00:00
-- url     : https://prove2.me/submissions/0ce91605-ff6f-498f-ade6-4e68f919f4e2

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_35.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlmostFinitelyGeneratedSerreClass
import Theorems.hex_31.hex_c8.Thm_GlobalTheory_CompanionTheory_AlmostFinite_AN_mono
import Theorems.hex_fd.hex_3e.Thm_GlobalTheory_CompanionTheory_AlmostFinite_an_bot
import Theorems.hex_e0.hex_61.Thm_GlobalTheory_CompanionTheory_AlmostFinite_AN_finset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AlmostFinite
variable {R : Type} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
namespace GlobalTheory.CompanionTheory.AlmostFinite
namespace AN
theorem _root_.solution {I : Ideal R} {c : R} (hI : I.FG) (hnil : IsNilpotent I)
    (hc : ∀ x : R, x ∉ I → ∃ n : ℕ, c ^ n ∈ Ideal.span {x} ⊔ I)
    {F : Submodule R M} (hF : F.FG) : AN c F := by
  have main : ∀ d j : ℕ, I ^ (j + d) = ⊥ → AN c (I ^ j • F) := by
    intro d
    induction d with
    | zero =>
      intro j hj
      rw [add_zero] at hj
      rw [hj, Submodule.bot_smul]
      exact an_bot c
    | succ d ih =>
      intro j hj
      have hA : AN c (I ^ (j + 1) • F) := ih (j + 1) (by rw [← hj]; congr 1; omega)
      obtain ⟨T, hT⟩ : (I ^ j • F).FG := Submodule.FG.smul (hI.pow) hF
      refine (AN.finset hc hA T fun t ht i hi => ?_).mono ?_
      · have ht' : t ∈ I ^ j • F := hT ▸ Submodule.subset_span ht
        rw [pow_succ', mul_smul]
        exact Submodule.smul_mem_smul hi ht'
      · rw [hT]; exact le_sup_right
  obtain ⟨k, hk⟩ := hnil
  have := main k 0 (by simpa using hk)
  simpa using this
end AN
end GlobalTheory.CompanionTheory.AlmostFinite
