-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.lker_HKer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T13:57:23.278033+00:00
-- url     : https://prove2.me/submissions/3658ab23-ac24-498d-989f-732c4760533e

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Theorems.hex_54.hex_b7.Thm_Formalism_MainNotions_LiftingTheory_lker_crysT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution [IsLocalRing O] (W : LocWach PD LL O v n) (hden : lker_Den LL O)
    (hFont : FontaineLe PD LL) : liftb_HKer W := by
  intro T₁ T₂ F hS
  obtain ⟨c1, c2, hOnto⟩ := hS
  refine ⟨lker_T₀ F hOnto hden, lker_ι F hOnto hden,
    ⟨Subtype.val_injective, lker_surj F hOnto, hOnto,
      fun x => ⟨fun h => ⟨⟨x, h⟩, rfl⟩, ?_⟩, fun y hy => hy⟩, ?_⟩
  · rintro ⟨y, rfl⟩
    exact y.2
  · obtain ⟨r, s, hr, hsp, hfs⟩ := lker_splitV F hOnto
    exact lker_crysT (lker_T₀ F hOnto hden) T₁ T₂ (lker_ι F hOnto hden).f F.f r s hr hsp hfs
      (LinearMap.ext fun x => LinearMap.mem_ker.1 x.2) (fun _ _ => rfl) F.equiv c1 c2 hFont
end Formalism.MainNotions.LiftingTheory
