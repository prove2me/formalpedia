-- Prove2me | solution 1 for GlobalTheory.Per.FontaineBound.fontaineLe_of_tied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:14:33.470069+00:00
-- url     : https://prove2.me/submissions/2cadfe6f-756f-444a-bcae-004ef99e2038

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_b4.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearIndepOnOfInvariant
import Definitions.hex_36.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RatioInvariantInK0Statement
import Definitions.hex_1b.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineInequalityDcrisFiniteConcreteRings
import Theorems.hex_15.hex_cf.Thm_GlobalTheory_Per_FontaineBound_dcris_finite_le_of_tied

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Module TensorProduct
open GlobalTheory GlobalTheory.Per GlobalTheory.Per.FontaineBound
namespace GlobalTheory.Per.FontaineBound
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), LocTied l P AI →
    ∀ K LL : FinExt l, FontaineLe (P.PD K) ↥LL.1 ∧
      ∀ (V : Type) [AddCommGroup V] [Module ↥LL.1 V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] ↥LL.1 V]
        [FiniteDimensional ↥LL.1 V] (ρ : Representation ↥LL.1 ↥(GK K) V),
        FiniteDimensional ↥LL.1 ↥(Dcris (P.PD K) ρ) :=
  fun _ _ _ _ T K LL => ⟨fun V _ _ _ _ _ ρ => (dcris_finite_le_of_tied T K LL V ρ).2,
    fun V _ _ _ _ _ ρ => (dcris_finite_le_of_tied T K LL V ρ).1⟩
end GlobalTheory.Per.FontaineBound
