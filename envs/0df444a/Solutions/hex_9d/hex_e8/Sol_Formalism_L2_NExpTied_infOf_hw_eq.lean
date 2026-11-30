-- Prove2me | solution 1 for Formalism.L2.NExpTied.infOf_hw_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:53:21.131397+00:00
-- url     : https://prove2.me/submissions/a0e842d3-7cef-45b6-8a31-932b438789c5

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_9d.hex_57.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedLevel
import Definitions.hex_cd.hex_39.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_ExpDefs
import Definitions.hex_9a.hex_5f.Def_Formalism_SharpRestriction_LevelLetterCocycles_TWSet
import Definitions.hex_19.hex_c2.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RingHomOfBaseOrderToFraction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2
open NX
attribute [instance] NExpTied.acgWt NExpTied.modWt NExpTied.fdWt
namespace Formalism.L2
namespace NExpTied
theorem _root_.solution {D : D7} (T T' : NExpTied D) (i : D.ntw.Tw) (j : ℕ) (b : Bool) (t : D.what₂.Tau) (hj : 1 ≤ j)
    (hjm : j ≤ D.R.m) (sh : ℂ) (hsh : D.naut.infG D.naut.etaT (embT D t) = {sh}) {lam lam' : Fin D.R.nV → ℤ}
    (h : HWAtF (cE D) (T.rhoW i j b).dual (kEmb D i b t) lam)
    (h' : HWAtF (cE D) (T'.rhoW i j b).dual (kEmb D i b t) lam') : NG.infOf lam = NG.infOf lam' := by
  rw [T.rhoW_wt i j b t hj hjm sh lam hsh h, T'.rhoW_wt i j b t hj hjm sh lam' hsh h']
end NExpTied
end Formalism.L2
