-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CechSerre.lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:40:22.975735+00:00
-- url     : https://prove2.me/submissions/c952efe5-8f62-46b4-af44-415eb28ea567

import Mathlib
import Definitions.hex_b1.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_CapOComp
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_30.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SerreClassOfCechSpectralSequence
import Theorems.hex_7c.hex_9f.Thm_CrystallineSemistableComparison_P_cls_surj
import Theorems.hex_e2.hex_92.Thm_P2M_CrystallineSemistableComparison_Auxfb_Dmem__3d5ec6e81b02


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
universe w v u
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CechSerre
variable {R : Type} [CommRing R] (K : DCx.{w} R) {n : ℕ}
namespace GlobalTheory.CompanionTheory.CechSerre
theorem _root_.solution {a : ℕ} (z : Zf K n a) (W : ∀ p q, K.X p q) (hs : ∀ p q, p + q + 1 ≠ n → W p q = 0)
    (hW : ∀ p r, p < a + 1 → (z.1.1.1 - K.D W) p r = 0) : clsZ K n a z ∈ Ff K n (a + 1) := by
  have hDW : K.D W ∈ K.T n := Auxfb.Dmem' K n W hs
  have hT : z.1.1.1 - K.D W ∈ K.T n := Submodule.sub_mem _ z.1.1.2 hDW
  have hc : K.tot.d n ⟨_, hT⟩ = 0 := Subtype.ext (by
    change K.D (z.1.1.1 - K.D W) = 0
    rw [map_sub, K.DD, D_zero K z.1, sub_zero])
  refine ⟨⟨⟨⟨_, hT⟩, hc⟩, hW⟩, ?_⟩
  refine ((P.cls_surj K.tot n).2.2.1 _ _ hc z.1.2).2 ?_
  have e : z.1.1.1 - K.D W - z.1.1.1 = K.D (-W) := by rw [map_neg]; abel
  cases n with
  | zero =>
    have hW0 : W = 0 := funext fun p => funext fun q => hs p q (by omega)
    show _ ∈ (⊥ : Submodule R _)
    rw [Submodule.mem_bot]
    refine Subtype.ext ?_
    change z.1.1.1 - K.D W - z.1.1.1 = 0
    rw [hW0]; simp
  | succ m =>
    have hWT : -W ∈ K.T m := Submodule.neg_mem _ fun p q h => hs p q (by omega)
    exact ⟨⟨_, hWT⟩, Subtype.ext e.symm⟩
end GlobalTheory.CompanionTheory.CechSerre
