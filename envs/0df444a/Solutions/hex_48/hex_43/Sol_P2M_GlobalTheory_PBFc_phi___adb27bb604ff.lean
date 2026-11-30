-- Prove2me | solution 1 for P2M_GlobalTheory_PBFc_phi___adb27bb604ff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T01:33:20.798648+00:00
-- url     : https://prove2.me/submissions/d302cffe-cf85-4dfc-b660-8ac10d094616

import Mathlib
import Definitions.hex_49.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrossTZeroRight
import Definitions.hex_76.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullAwChainsBijective
import Definitions.hex_d5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveTotalOfColumns
import Definitions.hex_03.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrossProductTwistedLeibnizRuleStatement
import Definitions.hex_13.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CochainProductVanishingAboveDegree
import Definitions.hex_c6.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CochainProductAlexanderWhitneyFormula
import Definitions.hex_fa.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCocycleClassesPullbackCup
import Definitions.hex_b6.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCocycleSimplicialLevelsCup
import Definitions.hex_41.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainsIsStrictlyLE
import Theorems.hex_68.hex_ae.Thm_GlobalTheory_PBFc_crossT_zero_right
import Theorems.hex_4b.hex_ca.Thm_GlobalTheory_PBFc_phi_apply
import Theorems.hex_c6.hex_dd.Thm_GlobalTheory_T_crossProductTwisted_leibniz_rule
import Theorems.hex_c8.hex_99.Thm_P2M_GlobalTheory_EtC_ClsSpec___eq_zero_ada308ec5345


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.PBFc
open GlobalTheory.EtC GlobalTheory.EtC.CupSpec GlobalTheory.EZ
variable (q : ℕ) {E : Spc} {N : ℕ} (V : E ⟶ ofCat (glCat N)) {B : Spc}
  (ℓ : twX E V ⟶ (Functor.const SimplexCategoryᵒᵖ).obj B) (i : ℤ)
namespace GlobalTheory.PBFc
theorem _root_.solution (z : ∀ j : Fin N, Cocycle ((chains (ZMod q)).obj B) (res _ (tw q ((j : ℕ) : ℤ))) (2 * ((j : ℕ) : ℤ)))
    (n m : ℤ) (hnm : n + 1 = m)
    (α : ∀ j : Fin N, Cochain ((chains (ZMod q)).obj E) (res _ (tw q (i - ((j : ℕ) : ℤ)))) (n - 2 * ((j : ℕ) : ℤ))) :
    phi q V ℓ i (fun j => (z j).1) m (fun j => δ (n - 2 * ((j : ℕ) : ℤ)) (m - 2 * ((j : ℕ) : ℤ)) (α j)) =
      δ n m (phi q V ℓ i (fun j => (z j).1) n α) := by
  have hs : ∀ (f : Fin N → Cochain (totChains (ZMod q) (twX E V)) (res _ (tw q i)) n),
      δ n m (∑ j, f j) = ∑ j, δ n m (f j) := fun f => map_sum (AddMonoidHom.mk' (δ n m) (δ_add n m)) f _
  rw [phi_apply, phi_apply, hs]
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ = δ n m _
  rw [GlobalTheory.T.crossProductTwisted_leibniz_rule V ℓ (twPairI q i ((j : ℕ) : ℤ)) (sub_add_cancel n _)
    (show n - 2 * ((j : ℕ) : ℤ) + 1 = m - 2 * ((j : ℕ) : ℤ) by omega) rfl hnm (by omega) (by omega),
    Cocycle.δ_eq_zero (z j), crossT_zero_right, smul_zero, add_zero]
end GlobalTheory.PBFc
