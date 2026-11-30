-- Prove2me | solution 1 for Formalism.MainNotions.WachCoordinates.Br.finalLat_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:06:10.794109+00:00
-- url     : https://prove2.me/submissions/739e9f2c-9c72-487b-b271-a22ffb2f3cc9

import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_a4.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExponentWindowSubsetShort
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_e0.hex_8d.Def_Lemmata_FirstBlockLemmaI_Imports
import Definitions.hex_0b.hex_aa.Def_Lemmata_GeneralBFactRightForm_Imports
import Definitions.hex_89.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondComparisonInCoordinates
import Theorems.hex_26.hex_84.Thm_Formalism_MainNotions_WachCoordinates_Br_lat_items
import Theorems.hex_07.hex_f1.Thm_Formalism_MainNotions_WachCoordinates_Br_boxM_le
import Theorems.hex_4e.hex_67.Thm_Formalism_MainNotions_WachCoordinates_Br_boxM_thin
import Theorems.hex_a0.hex_a3.Thm_Formalism_MainNotions_WachCoordinates_Br_box_of_kind
import Theorems.hex_d7.hex_48.Thm_Formalism_MainNotions_WachCoordinates_G_le_gPar
import Theorems.hex_61.hex_6b.Thm_P2M_Formalism_MainNotions_WachCoordinates___le_gPar_40d7990ada73


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
    {I : BaseId W} {T : LocLat G Qp LL O}
namespace Formalism.MainNotions.WachCoordinates.Br
theorem _root_.solution [IsDomain O] (Q : LocalWachInputs W I) (hcrys : IsCrys PD T.ρ) {j Gp S η h : ℕ}
    {ty : ZMod n → LT} {cuts : Finset (ZMod n)} {arcLen : ZMod n → ℕ}
    (hC : CutsOK n j ty cuts arcLen) (hg : gPar Gp S η ≤ h) (hS : SizesOK (gPar Gp S η) S h ty)
    (hK : ∀ i, JumpsAtE PD T W.emb i ((ty i).win Gp S η ∪ {0})) (C : Coord W I T) :
    Formalism.ExponentWindows.E.FinalLat (latOf C) (cutsOf hC) (kdOf ty) (bbOf ty) j Gp S η h := by
  obtain ⟨h9, hM, hh, hfree, hpull, hlt, hX, hP⟩ :=
    lat_items Q hcrys (box_of_kind (η_le_gPar Gp S η) hS hK) C
  exact
    { prim :=
        { p9 := h9
          p5M := fun i => hM i h (boxM_le (G_le_gPar Gp S η) (η_le_gPar Gp S η) hg hS i)
          frobeniusBounded_after := fun c hc k h1 h2 => hM _ Gp (boxM_thin (hC.2.2.2.2 c hc k h1 h2)).le
          pullFree := fun c _ => hpull c j
          free := hfree
          ltors := hlt }
      invX := hX
      invP := hP
      p5h := fun i => hh i _ le_rfl }
end Formalism.MainNotions.WachCoordinates.Br
