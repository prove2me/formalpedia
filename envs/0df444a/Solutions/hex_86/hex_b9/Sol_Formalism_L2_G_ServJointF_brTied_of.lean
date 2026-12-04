-- Prove2me | solution 1 for Formalism.L2.G.ServJointF.brTied_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:15:40.397661+00:00
-- url     : https://prove2.me/submissions/731ab566-92ac-4236-969d-239de6024029

import Definitions.hex_fb.hex_f6.Def_Formalism_LocalToGlobal_GroupLattices_ServJointF
import Definitions.hex_ca.hex_97.Def_Formalism_LocalToGlobal_HilbertRowConditions_ColumnsFunctionAtSubspaces
import Definitions.hex_9f.hex_e4.Def_Formalism_LocalToGlobal_GroupLattices_BrTied3Hold
import Theorems.hex_f0.hex_1d.Thm_Formalism_BranchingDeterminantCap_VacLev_sharp
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_14.hex_d7.Thm_Formalism_IncomingBounds_Cay_gen
import Theorems.hex_d8.hex_95.Thm_Formalism_L2_G_ServJoint_image_mem_nabla_iff
import Theorems.hex_18.hex_6a.Thm_Formalism_L2_G_ServJoint_level_operator_fixes_image
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw Formalism.L2.DIV Formalism.L2.Indef
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.ServJointF
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {K : Formalism.MainNotions.G.Consts}
  {Y : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl K Y cX}
variable {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ} {A3 : FamIn3 D.what₂.LL G Pl0 I0 Ty T m}
  {P0 : Subgroup G} {ψ0 : P0 →* D.what₂.LLˣ} {Ps : Subgroup G} {ψs : Ps →* D.what₂.LLˣ} {X0 : Formalism.BasicNotions.BaseLevelRowSide D}
namespace Formalism.L2.G.ServJointF
theorem _root_.solution {Zs : DefSub A3.fam3.amb3} {S0 : IndefData (A3.side3 P0 ψ0 Zs)} {S1 : IndefData (A3.side3 Ps ψs Zs)}
    {Dc : DefCols (A3.side3 Ps ψs Zs)} {Sp : SPer Dc} {C : ColData Dc Sp S1}
    {NuC : ∀ u, Submodule (𝓞 D.what₂.LL) (Fin (Dc.a u) → D.what₂.LL)} {I : DivisionCompatibilityDataThreeSided D A3 P0 ψ0 Ps ψs Zs S0 S1 X0 Dc}
    (hT : DivTied3 D A3 P0 ψ0 Ps ψs Zs S0 S1 X0 C NuC I) (hok : ∃ s : ℕ, A3.A.fam.Ok s)
    (hdc : ∀ (u : D.what₂.Word) (t : A3.fam3.base3.Tup) (x : Fin (Dc.a (I.wU u)) → D.what₂.LL) (F : Fin ((A3.side3 Ps ψs Zs).nV t) → D.what₂.LL),
      D.what₂.embLL (Dc.Pt (I.wU u) t x F) = D.what₂.perCol u (I.tup t) (D.jN u (I.eNu u x)) (I.jA t ((rV0 D A3.A Ps ψs t).mulVec F))) :
    (ColBrF.mk A3.fam3.base3 (A3.side3 Ps ψs Zs) Dc I.wU (fun u x => I.eNu u x) I.tup
      (fun t F => I.jA t ((rV0 D A3.A Ps ψs t).mulVec F)) S1.μ).Tied where
  mu := fun w => by rw [hT.mu1]; exact hT.tup.muAt w
  v0 := fun t F _ => by
    obtain ⟨s0, hOk⟩ := hok
    refine ⟨I.jA t ((rV0 D A3.A Ps ψs t).mulVec F), ?_⟩
    have h1 := (hT.sharp.forms t).op_eq ((rV0 D A3.A Ps ψs t).mulVec F)
    rw [ServJoint.level_operator_fixes_image hOk Ps ψs (A3.fam3.toSub2 Zs) t F] at h1
    exact h1
  gen := fun t F hF => by
    obtain ⟨s0, hOk⟩ := hok
    exact ((hT.sharp.Mtilde t).2 _).1 ((ServJoint.image_mem_nabla_iff hOk Ps ψs (A3.fam3.toSub2 Zs) t F).2 hF)
  dcPt := hdc
end Formalism.L2.G.ServJointF
