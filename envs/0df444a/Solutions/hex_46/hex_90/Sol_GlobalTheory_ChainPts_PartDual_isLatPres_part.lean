-- Prove2me | solution 1 for GlobalTheory.ChainPts.PartDual.isLatPres_part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T01:43:54.518873+00:00
-- url     : https://prove2.me/submissions/520abaf9-6253-4edd-8db0-3456dec7040b

import Mathlib
import Definitions.hex_a9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBaseEqChain
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_1c.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoRestrictPushforwardUnit
import Definitions.hex_44.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EAComm
import Definitions.hex_d1.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameLocal
import Definitions.hex_56.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalModelEmbeddingDecompUnique
import Theorems.hex_bd.hex_3e.Thm_GlobalTheory_ChainPts_PartDual_eA_app
import Theorems.hex_be.hex_0a.Thm_P2M_GlobalTheory_ChainPts_PartDual_part__comm_e4e3d5840063
import Theorems.hex_a1.hex_7f.Thm_GlobalTheory_ChainPts_PartDual_idem_of_frame
import Theorems.hex_ff.hex_c9.Thm_GlobalTheory_ChainPts_PartDual_rank_eq_of_frame
import Theorems.hex_42.hex_07.Thm_GlobalTheory_ChainPts_PartDual_isLat_part
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_75.hex_a7.Thm_GlobalTheory_CubeLift_app_app
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_79.hex_0e.Thm_GlobalTheory_PullInt_alg
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_4a.hex_18.Thm_GlobalTheory_ThetaMul_alg
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_94.hex_30.Thm_GlobalTheory_Twist_sec_ext_of_cover
import Theorems.hex_03.hex_15.Thm_GlobalTheory_UU_SymSec_alg
import Theorems.hex_75.hex_4b.Thm_GlobalTheory_WCub_alg
import Theorems.hex_35.hex_d4.Thm_GlobalTheory_WeightGen_HasGen_iso
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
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
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison GlobalTheory.ChainPts
open GlobalTheory.ChainParts
open GlobalTheory.Twist (resM app_resM resM_resM resM_smul sec_ext_of_cover resM_self)
open scoped Classical
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.PartDual
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
namespace GlobalTheory.ChainPts.PartDual
theorem _root_.solution (Z : LocM.Mdl Y i₀) {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {B : Vert.Model O} (h : B.X ⟶ Z.X) (hne : ∃ a, ((h ⁻¹ᵁ (Z.U a).1 : B.X.Opens) : Set B.X).Nonempty) {r r' : ℕ}
    (x : Fin r → Letter Dw) (σ : Fin r' → Fin r) (hσ : Function.Injective σ) (d : Bool) (P : EPres B (𝓞 E))
    (hP : IsEqLatPres Z h x d P) {n : ℕ} (c : Fin n → Γ(B.X, ⊤)) (b : Fin n → 𝓞 E)
    (hc : ∀ (a : Fin Z.m) (j : Fin r), ∑ k, restrictGlobal B.X (h ⁻¹ᵁ (Z.U a).1) (c k) *
      (h.app (Z.U a).1).hom (Z.alg a (embK Z.i.c (x j).1 (if d then H.bar (b k) else b k))) =
        if j ∈ Set.range σ then 1 else 0) (r₁ : ℕ) vb vb' iso :
    IsLatPres Z h (fun k => x (σ k)) d ⟨r₁, (partF c b).obj P.E, (partF c b).obj P.E', vb, vb', (partF c b).map P.ψ, iso⟩ := by
  obtain ⟨hr, s, h1, h2, h3⟩ := hP
  obtain ⟨a₀, ha₀⟩ := hne
  have e1 : ∀ a j, (eA P.E' c b).app _ (s a j) =
      (if j ∈ Set.range σ then (1 : Γ(B.X, h ⁻¹ᵁ (Z.U a).1)) else 0) • s a j := fun a j => by
    rw [eA_app P.E' c b (s a j) _ (fun k => h3 a j (b k)), hc]
  have e2 : ∀ a j, (eA P.E c b).app _ (P.ψ.hom.app _ (s a j)) =
      (if j ∈ Set.range σ then (1 : Γ(B.X, h ⁻¹ᵁ (Z.U a).1)) else 0) • P.ψ.hom.app _ (s a j) := fun a j => by
    rw [QCoh.app_app, ← eA_comm, ← QCoh.app_app, e1]
    exact (QCoh.appLinear P.ψ.hom _).map_smul _ _
  have i1 := idem_of_frame P.vb' ha₀ (h1.frame a₀) _ _ (e1 a₀)
  have i2 := idem_of_frame P.vb ha₀ (h2.frame a₀) _ _ (e2 a₀)
  have l1 := isLat_part Z h hr x σ hσ d d P.E' P.vb' c b s h1 e1 i1
  have l2 := isLat_part Z h hr x σ hσ d (!d) P.E P.vb c b _ h2 e2 i2
  refine ⟨rank_eq_of_frame vb' ha₀ (l1.frame a₀), _, l1, ?_⟩
  have e : (fun (a : Fin Z.m) (k : Fin r') => ((partF c b).map P.ψ).app (h ⁻¹ᵁ (Z.U a).1)
      ((partπ c b P.E' i1).app _ (s a (σ k)))) =
      fun a k => (partπ c b P.E i2).app _ (P.ψ.hom.app _ (s a (σ k))) := by
    funext a k
    rw [QCoh.app_app, QCoh.app_app, partπ_comm c b P.ψ i1 i2]
  exact e ▸ l2
end GlobalTheory.ChainPts.PartDual
