-- Prove2me | solution 1 for GlobalTheory.DelGlob.Inh.exists_realises_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:44:23.504515+00:00
-- url     : https://prove2.me/submissions/53b512bc-4b47-4c92-8a45-c6dee85dafc2

import Mathlib
import Definitions.hex_31.hex_c0.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_EpsilonConsistencyFiniteOrder
import Definitions.hex_15.hex_c4.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalFinite
import Definitions.hex_2a.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLocExtProper
import Definitions.hex_06.hex_57.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsRealisesNeOne
import Theorems.hex_db.hex_78.Thm_GlobalTheory_DelGlob_Inh_realises_self
import Theorems.hex_2d.hex_fa.Thm_GlobalTheory_DelGlob_Inh_exists_gterm_proper
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_2e.hex_7e.Thm_GlobalTheory_Published_RayClassFieldSt_exists_maximal
import Theorems.hex_a3.hex_17.Thm_ReciprocityTheory_Gal_exists_isPlaceOver


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.DelEps
open GroundTheory.Global (HeckeCharacter localAdelicChar)
open GroundTheory.Automorphic.GodementSection (localChar)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.DelGlob
variable {Ω : Type} [Field Ω]
attribute [instance] GTerm.fld GTerm.nf GTerm.alg GTerm.cl GTerm.algK GTerm.tow
open GlobalTheory.DelGlob.Inh
variable {L : Type} [Field L] [NumberField L] [Algebra L Ω] [IsAlgClosure L Ω]
variable {k : Type} [Field k] [NumberField k] [Algebra k Ω] [IsAlgClosure k Ω]
namespace GlobalTheory.DelGlob.Inh
theorem _root_.solution {A : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 k)} (h : IsPlaceOver A v) (n : ℤ) :
    ∃ (t : GTerm k Ω) (w : HeightOneSpectrum (𝓞 t.L)) (B : ValuationSubring Ω) (h' : IsPlaceOver B w), t.χ ≠ 1 ∧
      ∃ b g i, Realises (h := h') (GTerm.self t.χ t.op n) b g i := by
  obtain ⟨t, -, ht, -⟩ := exists_gterm_proper h 1 one_pos n
  obtain ⟨w⟩ : Nonempty (HeightOneSpectrum (𝓞 t.L)) := by
    obtain ⟨m, hm⟩ := Ideal.exists_maximal (𝓞 t.L)
    exact ⟨⟨m, hm.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hm (RingOfIntegers.not_isField _)⟩⟩
  obtain ⟨B, h'⟩ := exists_isPlaceOver Ω w
  exact ⟨t, w, B, h', ht, _, _, _, realises_self h' t.χ t.op n⟩
end GlobalTheory.DelGlob.Inh
