-- Prove2me | solution 1 for GlobalTheory.Mem.KeepRef.exists_weak_keep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T06:49:39.76417+00:00
-- url     : https://prove2.me/submissions/dc597fac-ae8a-4a66-aac9-399d7bec35ab

import Mathlib
import Definitions.hex_b5.hex_76.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksExistW
import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_5d.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IoPOfIsIoWAt
import Definitions.hex_e3.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeNonvanishing_Imports
import Definitions.hex_a8.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RealDatumPrerequisitesUpdateModels
import Theorems.hex_17.hex_41.Thm_GlobalTheory_Mem_KeepRef_exists_thPW_keep
import Theorems.hex_ac.hex_1f.Thm_GlobalTheory_Mem_KeepRef_realDatum_thetaPairWeil_update_third
import Theorems.hex_74.hex_d7.Thm_Formalism_HC_D7_q4
import Theorems.hex_7a.hex_91.Thm_Formalism_IndefR_Links_chainW_exists
import Theorems.hex_74.hex_fc.Thm_Formalism_IndefR_Links_kerYQ_exists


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
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Formalism.IndefR Formalism.IndefR.Links
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.WeilFull
open scoped TensorProduct InnerProductSpace
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.KeepRef
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
set_option maxHeartbeats 400000
namespace GlobalTheory.Mem.KeepRef
theorem _root_.solution (hI : Inputs D) (hX : IdemClass A) {F : Face D A} (hL : LiftsAt D A Ks F) (hF : SeedFacts D A Ks F)
    (Q : RealDat D A Ks → Prop)
    (hQM : ∀ R HX HV HE gE jX jV νY fdY ν0 fd0 νX fdX νV fdV ωP vP thF thG, Q R →
      Q (updM R HX HV HE gE jX jV νY fdY ν0 fd0 νX fdX νV fdV ωP vP thF thG))
    (hQ3 : ∀ R ωY ωX vac vacX vY vX ItY ItX ioY ioX Th, Q R → Q (R.upd3 ωY ωX vac vacX vY vX ItY ItX ioY ioX Th))
    (R : RealDat D A Ks) (h : R.Pre0 F) (hq : Q R) (hW : ModW R) (hω : WeilAt R A.μ0) (hV : ModVAt R A.μ0) (hl : LiftAt R A.μ0)
    (hr : RatAt R A.μ0) :
    ∃ R' : RealDat D A Ks, R'.Pre1 F ∧ R'.IsChainW ∧ R'.IsThPW ∧ R'.FullY ∧ R'.FullP ∧ Q R' ∧ SameAt R R' A.μ0 ∧
      ∀ i x, ∃ y, (R'.FW i).j (sg0 D A) y = R'.thG i A.μ0 (R'.jV i A.μ0 x) := by
  ((have x_mx := (exists_thPW_keep hI hX hL hF R h hW hω hV hl hr); obtain ⟨HX, HV, HE, gE, jX, jV, νY, fdY, ν0, fd0, νX, fdX, νV, fdV, ωP, vP, thF, thG, m⟩ := x_mx))
  ((have x_mx := (m _ rfl); obtain ⟨p2, t2, f2, s2, r2⟩ := x_mx))
  let Q' : RealDat D A Ks → Prop := fun R' => Q R' ∧ R'.IsThPW ∧ R'.FullP ∧ SameAt R R' A.μ0 ∧
      ∀ i x, ∃ y, (R'.FW i).j (sg0 D A) y = R'.thG i A.μ0 (R'.jV i A.μ0 x)
  have hQ' : ∀ R' ωY ωX vac vacX vY vX ItY ItX ioY ioX Th, Q' R' → Q' (R'.upd3 ωY ωX vac vacX vY vX ItY ItX ioY ioX Th) :=
    fun R' _ _ _ _ _ _ _ _ _ _ _ a => ⟨hQ3 _ _ _ _ _ _ _ _ _ _ _ _ a.1, realDatum_thetaPairWeil_update_third a.2.1 _ _ _ _ _ _ _ _ _ _ _, (by with_unfolding_all exact (a.2.2 :))⟩
  ((have x_mx := (kerYQ_exists hI hF Q' hQ' _ p2 ⟨hQM _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq, t2, f2, s2, r2⟩); obtain ⟨R3, p3, k3', q3⟩ := x_mx))
  ((have x_mx := (chainW_exists Q' hQ' R3 p3 k3' q3); obtain ⟨R4, p4, c4, f4, q4⟩ := x_mx))
  exact ⟨R4, p4, c4, q4.2.1, f4, q4.2.2.1, q4.1, q4.2.2.2⟩
end GlobalTheory.Mem.KeepRef
