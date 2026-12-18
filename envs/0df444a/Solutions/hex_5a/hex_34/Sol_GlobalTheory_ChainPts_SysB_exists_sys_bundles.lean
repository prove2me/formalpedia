-- Prove2me | solution 1 for GlobalTheory.ChainPts.SysB.exists_sys_bundles
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T12:01:56.994404+00:00
-- url     : https://prove2.me/submissions/a8e56eee-3a01-4c82-ab03-26cef2a2051e

import Mathlib
import Definitions.hex_db.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActMatApply
import Definitions.hex_a5.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartOfMaximal
import Definitions.hex_72.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentSheafLocalModelBundle
import Definitions.hex_c9.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentSectionsFormFrame
import Definitions.hex_b1.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaMapStatement
import Definitions.hex_4d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemModelMap
import Definitions.hex_66.hex_a6.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_RangeJSubsetAbLocus
import Definitions.hex_14.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyNoetherianBase
import Theorems.hex_1e.hex_cc.Thm_GlobalTheory_ChainPts_SysB_exists_sys
import Theorems.hex_d0.hex_cf.Thm_GlobalTheory_AbLaw_lbSheaf_isQuasicoherent
import Theorems.hex_7e.hex_0d.Thm_GlobalTheory_ArInt_Model_IsConst_dual
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_13.hex_66.Thm_GlobalTheory_HermFrame_IsHermFrame_dual
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_40.hex_76.Thm_GlobalTheory_TanSec_Frame_isFrame_sec
import Theorems.hex_ad.hex_09.Thm_GlobalTheory_TanSec_isVB_om
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_97.hex_c0.Thm_GlobalTheory_VB_IsVB_isQuasicoherent
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_6b.hex_19.Thm_GlobalTheory_VB_Sub_isQuasicoherent
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_99.hex_b8.Thm_ReciprocityTheory_L2DbarEstimates_I_dual
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO SCF)
open GlobalTheory.GroupBplus (AffOp IsPropG TorsionMap Tors)
open GlobalTheory.RingChain (RChain IsOf)
open GlobalTheory.LineNorm (IsTanBasis)
open GlobalTheory.OmegaHT (crd ToOpen)
open GlobalTheory.PDivGroup (muRoot omegaMap tateMap dualHom dlog)
open GlobalTheory.PerfdLat (PrismData ConstTate eps dualBaseChange bcTate piMap)
open GlobalTheory.Published (CycPerfd)
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.SysB
open GlobalTheory.ChainPts.DualPres GlobalTheory.GroupBplus
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
  {Z : LocM.Mdl Y i₀} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B : Vert.Model O} {h : B.X ⟶ Z.X}
  {r : ℕ} {x : Fin r → Letter Dw} {Om : AM B (𝓞 E)} {s : ∀ a : Fin Z.m, Fin r → Γ(Om.V, h ⁻¹ᵁ (Z.U a).1)}
variable [Fact p.Prime]
namespace GlobalTheory.ChainPts.SysB
theorem _root_.solution (h1 : RingExSt) (h2 : RingResSt) (h3 : RingActSt) (h4 : RingJSt) (h5 : RingRSt) (h6 : KerRSt)
    (h7 : OmegaResSt) (hH : HTSt) (h8 : RootSt) (h9 : PairSt) (hA : ActSt) (hF : FormSt) (h10 : FormResSt) (h11 : FormActSt)
    (hT : TanSt) (D : PrismData p) [IsLocallyNoetherian (Y Z.i).X] (hx : Function.Bijective x) (ho : ToOpen Z h)
    (hG : PropGOn Dw p h Z.t) (o : ℕ) {ζ : Γ(B.X, ⊤)} (hζ : IsPrimitiveRoot ζ (p ^ (o + 2))) :
    ∃ (Lie Om : AM B (𝓞 E)) (sL : _) (sO : _) (hL : IsEqLat Z h x false Lie sL)
      (hO : IsEqLat Z h (fun k => x k.rev) true Om sO) (π : Γ(B.X, ⊤)) (γ : ℕ → Γ(B.X, ⊤)) (n : ℕ)
      (M : 𝓞 E →+* Matrix (Fin n) (Fin n) ℤ) (C : ChainsBp p n o Lie Om π γ), IsRootOfP p π (p - 1) ∧
        (∀ k ≤ o, IsRootOfP p (γ k) (p ^ (k + 1))) ∧ IsSys C M ∧
          SysPt Z h x (fun k => x k.rev) hL.2.2.1.frame hO.2.2.1.frame C := by
  haveI := (GlobalTheory.TanSec.isVB_om E H Dw Xo p W Y i₀ Z r x hx).dual.isQuasicoherent
  have hfr : ∀ a, GlobalTheory.VB.IsFrame (GlobalTheory.TanSec.secX Z h x a) := fun a =>
    (GlobalTheory.TanSec.Frame.isFrame_sec E H Dw Xo p W Y i₀ Z r x hx a).pullback h
  obtain ⟨ρ, k⟩ := hA E H Dw Xo p W Y i₀ Z O B h r x hx hfr
  exact ⟨_, _, _, _, isEqLat_dual k, isEqLat_rev k, exists_sys h1 h2 h3 h4 h5 h6 h7 hH h8 h9 h10 h11 hT D hx ho k
    (hF E H Dw Xo p W Y i₀ Z B.X h r x hx hfr) hG o hζ⟩
end GlobalTheory.ChainPts.SysB
