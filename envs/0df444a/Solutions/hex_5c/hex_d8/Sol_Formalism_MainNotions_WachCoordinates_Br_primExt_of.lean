-- Prove2me | solution 1 for Formalism.MainNotions.WachCoordinates.Br.primExt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:06:24.104128+00:00
-- url     : https://prove2.me/submissions/5230bc1b-8b26-4961-8946-5805dee29008

import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_a4.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExponentWindowSubsetShort
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_e0.hex_8d.Def_Lemmata_FirstBlockLemmaI_Imports
import Definitions.hex_0b.hex_aa.Def_Lemmata_GeneralBFactRightForm_Imports
import Definitions.hex_89.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondComparisonInCoordinates
import Theorems.hex_db.hex_da.Thm_Formalism_MainNotions_WachCoordinates_Br_extension_lattice_intersection
import Theorems.hex_26.hex_84.Thm_Formalism_MainNotions_WachCoordinates_Br_lat_items
import Theorems.hex_4e.hex_67.Thm_Formalism_MainNotions_WachCoordinates_Br_boxM_thin
import Theorems.hex_73.hex_c3.Thm_Formalism_MainNotions_WachCoordinates_Br_boxH_le_HArc
import Theorems.hex_a0.hex_a3.Thm_Formalism_MainNotions_WachCoordinates_Br_box_of_kind
import Theorems.hex_8e.hex_e0.Thm_Formalism_MainNotions_WachCoordinates_Br_jumps_ext
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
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
theorem _root_.solution [IsDomain O] (Q : LocalWachInputs W I) (hH : HodgeExact PD LL O) {j Gp S η h rr : ℕ}
    {ty : ZMod n → LT} {cuts : Finset (ZMod n)} {arcLen : ZMod n → ℕ}
    (hC : CutsOK n j ty cuts arcLen) (hS : SizesOK (gPar Gp S η) S h ty)
    (hK : ∀ i, JumpsAtE PD T W.emb i ((ty i).win Gp S η))
    {C : Coord W I T} {C₀ : Coord W I W.one} (R : RealExt C C₀) (hE : R.Exact)
    (hses : IsSESLat (Qp := Qp) R.ι R.π) (hY : CrysLat PD R.Y) (e₀ : C₀.V)
    (hlift : ∀ c ∈ cuts, (R.ext hE).Lift e₀ c rr) :
    Formalism.ExponentWindows.E.PrimExt (R.ext hE) e₀ (cutsOf hC) j Gp rr
      (Formalism.ExponentWindows.E.HArc (gPar Gp S η) Gp S η (kdOf ty) (bbOf ty)) := by
  obtain ⟨hT, hO1, -⟩ := hH.2.1 T R.Y W.one R.ι R.π hses hY
  obtain ⟨h9, hM, hh, -, hpull, -, -, -⟩ := lat_items Q hY.2.2.2
    (box_of_kind (η_le_gPar Gp S η) hS fun i => jumps_ext hH R.ι R.π hses hY (hK i)) R.CY
  exact
    { lift := hlift
      p9 := h9
      p6 := extension_lattice_intersection R hE hses (Q.P6.2.2 T R.Y W.one R.ι R.π hT.2.2.2 hY.2.2.2 hO1.2.2.2)
      frobeniusBounded_after := fun c hc k h1 h2 => hM _ Gp (boxM_thin (hC.2.2.2.2 c hc k h1 h2)).le
      frobeniusCobounded_arc := fun c _ s _ => hh _ _ (boxH_le_HArc _ Gp S η ty c s)
      pullFree := fun c _ => hpull c j }
end Formalism.MainNotions.WachCoordinates.Br
