-- Prove2me | solution 1 for Formalism.IndefR.Links.kerPQ_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:32:22.020533+00:00
-- url     : https://prove2.me/submissions/b159ac94-1de9-4db9-aea6-3584873c6be3

import Definitions.hex_1a.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksExist
import Definitions.hex_68.hex_bb.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksW
import Definitions.hex_b5.hex_76.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksExistW
import Theorems.hex_fc.hex_d1.Thm_Formalism_IndefR_Links_RealDat_weak_chain_of_theta_update
import Theorems.hex_e4.hex_44.Thm_Formalism_IndefR_Links_RealDat_full_Y_of_theta_update
import Theorems.hex_fe.hex_45.Thm_Formalism_IndefR_Links_RealDat_preliminary_of_frame_update
import Theorems.hex_07.hex_da.Thm_Formalism_IndefR_Links_exists_localWeil_vacuum_kernel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.WeilFull Formalism.IndefR.Fin Formalism.IndefR.Eqv
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {F : Face D A}
namespace Formalism.IndefR.Links
theorem _root_.solution (hI : Inputs D) (hF : SeedFacts D A Ks F) (Q : RealDat D A Ks → Prop)
    (hQ4 : ∀ R ωP vacP vP ioP thF thG, Q R → Q (R.upd4 ωP vacP vP ioP thF thG))
    (R : RealDat D A Ks) (h : R.Pre1 F) (hc : R.IsChainW) (hf : R.FullY) (hq : Q R) :
    ∃ R' : RealDat D A Ks, R'.Pre1 F ∧ R'.IsChainW ∧ R'.FullY ∧ R'.KerP ∧ Q R' := by
  obtain ⟨ωP, vacP, vP, hk⟩ := exists_localWeil_vacuum_kernel hI.weil hI.vac hI.thPVec hI.ptStable hI.cartan hI.selfDual hI.vecTheta hF R h
  exact ⟨_, RealDat.preliminary_of_frame_update h _ _ _ _ _ _, RealDat.weak_chain_of_theta_update hc _ _ _ _ _ _, RealDat.full_Y_of_theta_update hf _ _ _ _ _ _, hk,
    hQ4 _ _ _ _ _ _ _ hq⟩
end Formalism.IndefR.Links
