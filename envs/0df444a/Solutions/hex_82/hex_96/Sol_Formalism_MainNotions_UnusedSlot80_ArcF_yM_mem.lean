-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.ArcF.yM_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:10:19.251138+00:00
-- url     : https://prove2.me/submissions/5f9a5ebf-e459-48b0-aa06-f6febbbf80d6

import Definitions.hex_c4.hex_24.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfFrame
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Theorems.hex_2d.hex_2c.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_phiA_pow_comp
import Theorems.hex_3c.hex_68.Thm_Formalism_MainNotions_LiftingTheory_tr_vanish_int
import Theorems.hex_3e.hex_6c.Thm_Formalism_MainNotions_UnusedSlot80_ArcC_arc_ring
import Theorems.hex_b1.hex_2b.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_arith_M
import Theorems.hex_e0.hex_21.Thm_P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers__A_pow_mem_A__f49f42c0b392


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.ArcF
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.UnusedSlot80.PhiPowers TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.UnusedSlot80.ArcF
theorem _root_.solution [IsDomain O] (hR : Formalism.MainNotions.LiftingTheory.UniformizerRingClause W) (hTr : Formalism.MainNotions.LiftingTheory.coreTr W)
    (hCA : Formalism.MainNotions.LiftingTheory.CaseA W) (h5p : 5 ≤ PD.p) (A : Formalism.MainNotions.ArcLiftingSetup.ArcP n) (hA : A.OK) (a : ZMod n)
    (e : ℕ) (hje : A.j ≤ e) :
    ∃ ν ∈ W.AΔ, ((W.φA ^ e) W.π₀) ^ A.M PD.p = W.π₀ * Formalism.MainNotions.ArcLiftingSetup.abelian₂ W A a e ^ 2 * ν := by
  have hl : 2 ≤ PD.p := PD.hp.two_le
  obtain ⟨B, hB, hv⟩ := Formalism.MainNotions.LiftingTheory.tr_vanish_int W hR A.j (2 * A.G₀) (A.M PD.p) (A.M PD.p) le_rfl
    (Formalism.MainNotions.UnusedSlot80.Relay2.arith_M PD.p A.G₀ A.h hl hA.2.2.2.2.2.1)
  obtain ⟨uu, huu, hJJ⟩ := Formalism.MainNotions.UnusedSlot80.ArcC.arc_ring W (hTr hCA).2.1 hR.1 h5p A hA a e hje
  have H := congrArg (W.φA ^ (e - A.j)) hv
  rw [phiA_pow_comp W e A.j hje, map_mul, hJJ] at H
  exact ⟨(W.φA ^ (e - A.j)) B * uu, W.AΔ.mul_mem (φA_pow_mem_AΔ W hB _) huu, by rw [H]; ring⟩
end Formalism.MainNotions.UnusedSlot80.ArcF
