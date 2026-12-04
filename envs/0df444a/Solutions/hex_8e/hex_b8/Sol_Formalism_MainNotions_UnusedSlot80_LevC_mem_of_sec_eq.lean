-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.LevC.mem_of_sec_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:41:23.742897+00:00
-- url     : https://prove2.me/submissions/5131dbfb-0c7e-4a6e-b001-0a5dd154f27d

import Definitions.hex_60.hex_7e.Def_Formalism_SharpRestriction_LevelLetterCocycles_InFNcSmul
import Definitions.hex_d6.hex_92.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemOfSecEq
import Theorems.hex_f7.hex_3a.Thm_Formalism_MainNotions_UnusedSlot80_LevC_inFNc_add
import Theorems.hex_c4.hex_74.Thm_Formalism_MainNotions_UnusedSlot80_ArcC_arc_sat
import Theorems.hex_3e.hex_b5.Thm_Formalism_MainNotions_UnusedSlot80_ArcC_arc_up
import Theorems.hex_30.hex_83.Thm_Formalism_MainNotions_UnusedSlot80_LevC_Ctx_hCA
import Theorems.hex_e0.hex_b3.Thm_Formalism_MainNotions_UnusedSlot80_LevC_inFNc_smul
import Theorems.hex_b8.hex_fc.Thm_Formalism_MainNotions_UnusedSlot80_LevC_inFr_zero
import Theorems.hex_20.hex_c5.Thm_Formalism_MainNotions_UnusedSlot80_LevC_inN_of_piLam
import Theorems.hex_7e.hex_33.Thm_Formalism_MainNotions_UnusedSlot80_LevC_lA_mem
import Theorems.hex_76.hex_ff.Thm_Formalism_MainNotions_UnusedSlot80_LevC_lE_mul
import Theorems.hex_e8.hex_30.Thm_Formalism_MainNotions_UnusedSlot80_LevC_lam_unit
import Theorems.hex_a1.hex_24.Thm_Formalism_MainNotions_UnusedSlot80_LevC_piLam_of_sec
import Theorems.hex_b9.hex_83.Thm_Formalism_MainNotions_UnusedSlot80_LevC_repVV_lA
import Theorems.hex_e3.hex_6c.Thm_Formalism_MainNotions_UnusedSlot80_LevC_repVV_sub
import Theorems.hex_76.hex_72.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_inMultiple_smul
import Theorems.hex_e9.hex_8f.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_inMultiple_sub
import Theorems.hex_27.hex_c7.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_lA_mem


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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LevC
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
open Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80.PhiPowers
variable [IsDomain O] [NeZero n]
variable {W}
namespace Formalism.MainNotions.UnusedSlot80.LevC
theorem _root_.solution (C : Ctx W) (A : ArcP n) (hA : A.OK) (c' : ZMod n) (hc' : c' ∈ A.cuts)
    (T : LocLat G Qp LL O) (hT : Win W A T) {d : ℕ} (b : Fin d → W.DD T) (sol : Fin d → ℕ → Fin d → LL)
    (hb : IsHor W T c' b sol) (e : ℕ) (x z : W.DD T) (k k' t : ℕ) (f : Fin d → W.EE)
    (hxP : InFP W T c' e 1 (abelian₂ W A (c' + (e : ZMod n)) e • x))
    (hzP : InFP W T c' e 1 (abelian₂ W A (c' + (e : ZMod n)) e • z))
    (hzN : InFNc W T (c' + (e : ZMod n)) 1 z)
    (hx : RepVV W T c' e (A.M PD.p) (abelian₂ W A (c' + (e : ZMod n)) e) b sol (lA W ^ k • x) f)
    (hz : RepVV W T c' e (A.M PD.p) (abelian₂ W A (c' + (e : ZMod n)) e) b sol (lA W ^ k' • z)
      (fun m => lE W t * f m)) :
    InFNc W T (c' + (e : ZMod n)) 1 x := by
  set Λ := abelian₂ W A (c' + (e : ZMod n)) e with hΛdef
  have r1 := repVV_lA T c' e _ _ b sol x f (k + k' + t) k hx
  have r2 := repVV_lA T c' e _ _ b sol z _ (k' + k) k' hz
  have hsec : (fun m => lE W (k' + k) * (lE W t * f m)) = (fun m => lE W (k + k' + t) * f m) := by
    funext m; rw [lE_mul]; congr 2; ring
  rw [hsec] at r2
  have r3 := repVV_sub W C.hinj T c' e _ _ b sol _ _ _ _ r1 r2
  rw [sub_self] at r3
  have hΛu := lam_unit W C.hR A (c' + (e : ZMod n)) e
  have hwP : InFP W T c' e 1 (Λ • (lA W ^ (k + (k + k' + t)) • x - lA W ^ (k' + (k' + k)) • z)) := by
    rw [smul_sub, smul_comm Λ, smul_comm Λ (lA W ^ (k' + (k' + k)))]
    exact Formalism.MainNotions.UnusedSlot80.Relay2.inMultiple_sub W T c' e _ (Formalism.MainNotions.UnusedSlot80.Relay2.inMultiple_smul W T c' e _ (lA_mem W _) hxP)
      (Formalism.MainNotions.UnusedSlot80.Relay2.inMultiple_smul W T c' e _ (lA_mem W _) hzP)
  have hw := piLam_of_sec W C.hR C.hsatP C.hCA T hT.1 A c' e _ b sol hb.1 _ hwP _ r3 (fun m => inFr_zero W)
  have hwN := inN_of_piLam W C.hR.1 T A c' e
    (Formalism.MainNotions.UnusedSlot80.ArcC.arc_up W C.hs C.hR C.h5 A hA c' hc' e T hT) _ hw
  have hzN' := inFNc_smul C.hR.1 T _ (lA_mem W (k' + (k' + k))) hzN
  have hxN := inFNc_add T _ hwN hzN'
  rw [sub_add_cancel] at hxN
  exact Formalism.MainNotions.UnusedSlot80.ArcC.arc_sat W C.hCA C.hsat C.hR T hT.1 A c' e
    (Formalism.MainNotions.UnusedSlot80.ArcC.arc_up W C.hs C.hR C.h5 A hA c' hc' e T hT) x hxP ⟨_, hxN⟩
end Formalism.MainNotions.UnusedSlot80.LevC
