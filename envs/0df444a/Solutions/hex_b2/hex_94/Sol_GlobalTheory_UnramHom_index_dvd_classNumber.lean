-- Prove2me | solution 1 for GlobalTheory.UnramHom.index_dvd_classNumber
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:08:30.889144+00:00
-- url     : https://prove2.me/submissions/1ed717dd-b3bd-497c-972c-805f6ece3700

import Mathlib
import Definitions.hex_6e.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GlobalCore
import Definitions.hex_c9.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRingClassHost
import Definitions.hex_b5.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IndexDvdClassNumber

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass GlobalTheory.Cut
open GlobalTheory GlobalTheory.UnramHom
open Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr GlobalTheory.HeckeGal GlobalTheory.Mem.UnitIndex Filter
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
omit [IsAlgClosure E Ω]
namespace GlobalTheory.UnramHom
theorem _root_.solution {art : Ideles E →* Gab E Ω} (ha : IsGlobalArtin art) :
    ((classHom E).ker.map art).index ∣ classNumber E := by
  refine (Subgroup.index_map_dvd _ ha.quot.surjective).trans ?_
  rw [Subgroup.index_ker, classNumber, ← Nat.card_eq_fintype_card]
  exact Subgroup.card_subgroup_dvd_card _
end GlobalTheory.UnramHom
