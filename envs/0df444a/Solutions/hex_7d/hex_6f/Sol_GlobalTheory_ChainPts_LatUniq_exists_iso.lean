-- Prove2me | solution 1 for GlobalTheory.ChainPts.LatUniq.exists_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-17T23:54:53.644506+00:00
-- url     : https://prove2.me/submissions/109e50cf-0123-4c5e-aeac-bd0855996205

import Mathlib
import Definitions.hex_6b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTransport
import Definitions.hex_a5.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartOfMaximal
import Definitions.hex_21.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeUniquenessOfCovering
import Theorems.hex_62.hex_05.Thm_GlobalTheory_ChainPts_LatUniq_hom_ext
import Theorems.hex_2f.hex_2c.Thm_GlobalTheory_ChainPts_LatUniq_exists_hom_isLat
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_34.hex_56.Thm_GlobalTheory_AdicColimit_IsAdicColimit_hom_ext
import Theorems.hex_5a.hex_ee.Thm_GlobalTheory_CoverGlue_hom_ext
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_38.hex_0f.Thm_GlobalTheory_GenScheme_hom_ext
import Theorems.hex_56.hex_53.Thm_GlobalTheory_KernelYoneda_hom_ext
import Theorems.hex_6d.hex_a3.Thm_GlobalTheory_MatchCoord_MeetsOpens_hom_ext
import Theorems.hex_3b.hex_89.Thm_GlobalTheory_PointwiseRegular_hom_ext
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_d2.hex_87.Thm_GlobalTheory_Published_FormalAlgebraisation_Morphisms_hom_ext
import Theorems.hex_07.hex_d9.Thm_GlobalTheory_QuotientDescent_hom_ext
import Theorems.hex_ef.hex_96.Thm_GlobalTheory_SS_ArcInf_IsChart_hom_ext
import Theorems.hex_5b.hex_37.Thm_GlobalTheory_SectionsProduct_exists_sec_of_cover
import Theorems.hex_fd.hex_0a.Thm_GlobalTheory_Specialise_LocAt_hom_ext
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_09.hex_09.Thm_GlobalTheory_TwistLoc_exists_sec_of_cover
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_c6.hex_de.Thm_GlobalTheory_Twist_exists_sec_of_cover
import Theorems.hex_94.hex_30.Thm_GlobalTheory_Twist_sec_ext_of_cover
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_39.hex_d0.Thm_GlobalTheory_ZM_SFam_hom_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext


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
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM sec_ext_of_cover exists_sec_of_cover)
open Formalism.MainNotions.DIV.Cons (intO SCF)
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.LatUniq
open GlobalTheory.FieldPtGlue GlobalTheory.ShFam.Pad.Pull
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
  {Z : LocM.Mdl Y i₀}
namespace GlobalTheory.ChainPts.LatUniq
theorem _root_.solution (hp : p.Prime) (hW : (p : ℂ) ∈ W.nonunits) [IsDiscreteValuationRing (Z.i.c.V W)]
    {B : Vert.Model (Z.i.c.V W)} (hN : GlobalTheory.IsNormalScheme B.X) {h : B.X ⟶ Z.X} {a : Fin Z.m}
    (ha : ((h ⁻¹ᵁ (Z.U a).1 : B.X.Opens) : Set B.X).Nonempty) {r : ℕ} {x : Fin r → Letter Dw} {d b : Bool}
    {Λ : Type} [CommRing Λ] {F G : AM B Λ} (vF : GlobalTheory.VB.IsVB F.V r) (vG : GlobalTheory.VB.IsVB G.V r)
    {s : ∀ a : Fin Z.m, Fin r → Γ(F.V, h ⁻¹ᵁ (Z.U a).1)} {s' : ∀ a : Fin Z.m, Fin r → Γ(G.V, h ⁻¹ᵁ (Z.U a).1)}
    (hF : IsLat Z h x d b F.V s) (hG : IsLat Z h x d b G.V s') (χ : Fin r → Λ → Γ(B.X, h ⁻¹ᵁ (Z.U a).1))
    (aF : ∀ i c, (F.ρ c : F.V ⟶ F.V).app _ (s a i) = χ i c • s a i)
    (aG : ∀ i c, (G.ρ c : G.V ⟶ G.V).app _ (s' a i) = χ i c • s' a i) :
    ∃ e : F ≅ G, ∀ i, e.hom.hom.app _ (s a i) = s' a i := by
  obtain ⟨u, hu⟩ := exists_hom_isLat hp hW hN ha vF vG hF hG
  obtain ⟨v, hv⟩ := exists_hom_isLat hp hW hN ha vG vF hG hF
  refine ⟨Action.mkIso ⟨u, v, hom_ext vF ha (hF.frame a) fun i => ?_, hom_ext vG ha (hG.frame a) fun i => ?_⟩
    fun c => hom_ext vG ha (hF.frame a) fun i => ?_, hu⟩
  · change v.app _ (u.app _ (s a i)) = s a i
    rw [hu, hv]
  · change u.app _ (v.app _ (s' a i)) = s' a i
    rw [hv, hu]
  · change u.app _ ((F.ρ c : F.V ⟶ F.V).app _ (s a i)) = (G.ρ c : G.V ⟶ G.V).app _ (u.app _ (s a i))
    rw [aF, hu, aG, Scheme.Modules.Hom.app_smul, hu]
end GlobalTheory.ChainPts.LatUniq
