-- Prove2me | solution 1 for GlobalTheory.Mem.R3.Res.nzAt_scal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:19:22.750316+00:00
-- url     : https://prove2.me/submissions/62c45c04-61f7-48d5-af83-088163f490cf

import Mathlib
import Definitions.hex_2e.hex_10.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DefiniteSideNonzeroIndexPlacesAnyColumnsScale
import Definitions.hex_f6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeoHalfUpd
import Definitions.hex_35.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_InGeoGeoScalIff
import Theorems.hex_e6.hex_8e.Thm_Formalism_IndefR_Links_RealDat3_zs_updS
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_2f.hex_9c.Thm_GlobalTheory_Mem_R3_cx_Iw_scal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie GlobalTheory.Mem.Col2
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Mem.R3.Res
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T T' : Type}
  {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
set_option maxHeartbeats 4000000
namespace GlobalTheory.Mem.R3.Res
theorem _root_.solution (R : RealDat3 D A3 Ks) (F : Face3 D A3) (kap lam)
    (F0 : HeightOneSpectrum (𝓞 D.what₂.LL) → Fin D.R.m → ℝ) (j : Fin D.R.m) (w : HeightOneSpectrum (𝓞 D.what₂.LL)) :
    NzAt (R.updS kap lam) F F0 j w ↔ NzAt R F F0 j w := by
  have e1 : (s0Of (R.updS kap lam) F).Iw j A3.A.μ0 w = (s0Of R F).Iw j A3.A.μ0 w :=
    cx_Iw_scal (R.toCx3 F) F.cr (fun _ => kap) lam R.err0 false j A3.A.μ0 w
  have e2 : zsOf (R.updS kap lam) F = zsOf R F := RealDat3.zs_updS kap lam
  unfold NzAt
  rw [e1]
  exact or_congr Iff.rfl (or_congr (not_congr (Eq.congr_left (congrArg (fun s =>
    Formalism.DivisionValues.jw ((A3.side3 F.P0 F.ψ0 s).HT j A3.A.μ0) w ((A3.side3 F.P0 F.ψ0 s).Tl j A3.A.μ0)) e2))) Iff.rfl)
end GlobalTheory.Mem.R3.Res
