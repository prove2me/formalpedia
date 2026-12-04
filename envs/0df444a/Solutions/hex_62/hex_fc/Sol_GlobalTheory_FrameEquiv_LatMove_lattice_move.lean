-- Prove2me | solution 1 for GlobalTheory.FrameEquiv.LatMove.lattice_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:45:50.257064+00:00
-- url     : https://prove2.me/submissions/3b32597a-4923-4b7d-9ca2-1c1dd0d04b8a

import Mathlib
import Definitions.hex_a7.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasWitness
import Definitions.hex_7e.hex_57.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MarkedLatticeIsometryDoubleCosetMove
import Definitions.hex_e6.hex_a5.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_OrthonormalBaseFrameNeg
import Definitions.hex_ca.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalMatrixIsRatOf
import Theorems.hex_68.hex_29.Thm_GlobalTheory_FrameEquiv_LatMove_rational_matrix_isRatOf
import Theorems.hex_ab.hex_dc.Thm_GlobalTheory_FrameEquiv_LatMove_kappa_eq
import Theorems.hex_7a.hex_27.Thm_GlobalTheory_FrameEquiv_LatMove_flip_congr
import Theorems.hex_0a.hex_5e.Thm_Formalism_FrobeniusOrbits_Final_cmType
import Theorems.hex_83.hex_3e.Thm_Formalism_MainNotions_G_IsCs_three_le
import Theorems.hex_3a.hex_23.Thm_GlobalTheory_FramePeriod_cmType
import Theorems.hex_8a.hex_62.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GeneralDiagonalMatrix_stabLat_one
import Theorems.hex_7d.hex_87.Thm_GlobalTheory_LettersCheck_isInfEmb_unique
import Theorems.hex_a3.hex_db.Thm_GlobalTheory_MarkCoset_finVec_div
import Theorems.hex_58.hex_ee.Thm_GlobalTheory_MarkCoset_latG_spec
import Theorems.hex_5b.hex_b4.Thm_GlobalTheory_MarkCoset_rational_matrix
import Theorems.hex_18.hex_b2.Thm_GlobalTheory_MarkCoset_transport
import Theorems.hex_1f.hex_f4.Thm_GlobalTheory_ShortMoveIso_map_mem_half
import Theorems.hex_a6.hex_0c.Thm_GlobalTheory_ShortMoveIso_transport
import Theorems.hex_67.hex_72.Thm_GlobalTheory_WeilExp_val_mul
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_3b.hex_8b.Thm_UpperTheory_Reformulated_B_Qh26_isInfEmb_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.FrameEquiv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FrameEquiv GlobalTheory.FrameEquiv.LatMove
set_option maxHeartbeats 1000000
namespace GlobalTheory.FrameEquiv.LatMove
theorem _root_.solution : ∀ (D : D7) (H : Geo.Tor.Host D.host.E) (Dw : Datum H) (l : Geo.Tor.Level H) (Xo : Moduli Dw l) (c : Coeff l) (σ : c.F →+* ℂ) (W : HSp D) (U : Unf Xo c σ W.rank) (dict : GA D W → Σ k, Frame (U.X k).Ψ W.rank) (ι : Dw.La →ₗ[𝓞 D.host.E] (Fin W.rank → D.host.E)) (x₀ : (D.host.E →+* ℂ) → Matrix (Fin W.rank) (Fin W.rank) ℂ), GeoSet W U dict x₀ → LatEmb W ι → ∀ d : GlobalTheory.IndefiniteRowSideFullHecke.ColumnDataLaws.DictDat U, d.Is W rfl dict ι x₀ → ∀ (κ : GA D W) (lev : Dw.La →ₗ[𝓞 D.host.E] Dw.La), GlobalTheory.IndefiniteRowSideFullHecke.GeneralDiagonalMatrix.StabLat W κ → GlobalTheory.IndefiniteRowSideFullHecke.GeneralDiagonalMatrix.LevAgrees W ι l.M (Mfr l) κ lev → ∀ h γ γ' : GA D W, d.At W rfl dict ι x₀ h γ → d.At W rfl dict ι x₀ (h * κ) γ' → ∃ (ga : GL (Fin W.rank) D.host.E) (hs : SameSp (U.X (dict h).1) (U.X (dict (h * κ)).1)), GlobalTheory.Ker.IsRatOf W ga (γ' * γ⁻¹) ∧ IsUn (U.X (dict (h * κ)).1) ga ∧ mapL ga (U.X (dict h).1).Λ = (U.X (dict (h * κ)).1).Λ ∧ lact ga (castFr hs.psi (dict h).2) = (dict (h * κ)).2 ∧ ∀ a ∈ Mfr l • (⊤ : Submodule (𝓞 D.host.E) Dw.La), ∃ u ∈ (U.X (dict (h * κ)).1).Λ, (ga : Matrix (Fin W.rank) (Fin W.rank) D.host.E) *ᵥ (d.φ (dict h).1 (d.F.t (d.ik (dict h).1) (lev a)) : Fin W.rank → D.host.E) = (d.φ (dict (h * κ)).1 (d.F.t (d.ik (dict (h * κ)).1) a) : Fin W.rank → D.host.E) + l.M • u := by
  intro D H Dw l Xo c σ W U dict ι x₀ hG _ d hd κ lev hκ hlev h γ γ' hat hat'
  obtain ⟨-, hU, -, -, hW, -⟩ := hG
  obtain ⟨⟨hγ, hΛ, hm⟩, hfr⟩ := hat
  obtain ⟨⟨hγ', hΛ', hm'⟩, hfr'⟩ := hat'
  have hδ : γ' * γ⁻¹ ∈ GQ W := mul_mem hγ' (inv_mem hγ)
  obtain ⟨δ, hδu, hδf, hδa⟩ := GlobalTheory.MarkCoset.rational_matrix W _ hδ
  have hprod : γ' * γ⁻¹ * (γ * h) * κ = γ' * (h * κ) := by group
  have hκ1 : latGHat W κ = latGHat W 1 := by
    unfold latGHat
    rw [hκ.2, (GlobalTheory.IndefiniteRowSideFullHecke.GeneralDiagonalMatrix.stabLat_one W).2]
  have hpsi : ∀ k k', (U.X k).Ψ = (U.X k').Ψ := fun k k' =>
    Finset.ext fun τ => ((hU.2.1 k).2 τ).trans ((hU.2.1 k').2 τ).symm
  obtain ⟨τ₀, hτ₀⟩ : ∃ τ, τ ∈ (U.X (dict h).1).Ψ := by
    by_cases h0 : D.host.φ₀ ∈ (U.X (dict h).1).Ψ
    · exact ⟨_, h0⟩
    · exact ⟨_, not_not.1 (mt ((U.X (dict h).1).cmType _).2 h0)⟩
  have hξ : (U.X (dict h).1).ξ0 = (U.X (dict (h * κ)).1).ξ0 := (hW _).2.trans (hW _).2.symm
  have hs : SameSp (U.X (dict h).1) (U.X (dict (h * κ)).1) :=
    ⟨hpsi _ _, (hW _).1.trans (hW _).1.symm, (hU.2.1 _).1.trans (hU.2.1 _).1.symm, hξ,
      kappa_eq _ _ τ₀ hτ₀ (hpsi _ _ ▸ hτ₀) hξ⟩
  obtain ⟨ht1, ht2⟩ := GlobalTheory.ShortMoveIso.transport (finHom W) (latGHat W)
    (fun g => (GlobalTheory.MarkCoset.latG_spec D W g).2) l.M (γ' * γ⁻¹) (γ * h) κ hκ1
  rw [hprod] at ht1 ht2
  have hmem : ∀ v, v ∈ (U.X (dict h).1).Λ ↔ finVec W v ∈ latGHat W (γ * h) := fun v => by
    rw [← (GlobalTheory.MarkCoset.latG_spec D W _).1, ← SetLike.mem_coe, hΛ]
    exact Set.ext_iff.1 (Set.image_id _) v
  have hmem' : ∀ v, v ∈ (U.X (dict (h * κ)).1).Λ ↔ finVec W v ∈ latGHat W (γ' * (h * κ)) := fun v => by
    rw [← (GlobalTheory.MarkCoset.latG_spec D W _).1, ← SetLike.mem_coe, hΛ']
    exact Set.ext_iff.1 (Set.image_id _) v
  have hlat : ∀ v, v ∈ (U.X (dict h).1).Λ ↔ δ.1 *ᵥ v ∈ (U.X (dict (h * κ)).1).Λ := fun v => by
    rw [hmem, hmem', ht1, hδf]
  have hM0 : l.M ≠ 0 := by have := l.three_le; omega
  have hG' : (U.X (dict (h * κ)).1).Gm = -W.gram.transpose := (hW _).1
  refine ⟨δ, hs, rational_matrix_isRatOf W _ hδ τ₀ _ (hd.1 _ ⟨τ₀, hτ₀⟩) δ (hδa _ _ (hd.1 _ ⟨τ₀, hτ₀⟩)),
    fun u v => by rw [hG']; exact hδu u v, ?_, ?_, fun a ha => ?_⟩
  · ext v
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (hlat u).1 hu
    · intro hv
      have hri : δ.1 *ᵥ ((δ⁻¹).1 *ᵥ v) = v := by rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
      exact ⟨(δ⁻¹).1 *ᵥ v, (hlat _).2 (by rw [hri]; exact hv), hri⟩
  · funext τ
    have hτ : τ.1 ∈ (U.X (dict h).1).Ψ := by rw [hs.psi]; exact τ.2
    have e1 := hfr ⟨τ.1, hτ⟩
    have e2 := hfr' τ
    have hth := hd.1 _ τ
    rw [GlobalTheory.LettersCheck.isInfEmb_unique τ.1 _ _ (hd.1 _ ⟨τ.1, hτ⟩) hth] at e1
    have hmul : ∀ a b : GA D W, archM W (d.th _ τ) (a * b) = archM W (d.th _ τ) a * archM W (d.th _ τ) b := by
      intro a b
      rw [archM, archM, archM, map_mul, Units.val_mul, Matrix.map_mul]
    have hone : archM W (d.th _ τ) κ = 1 := by
      rw [archM, show infHom W κ = 1 from hκ.1, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]
    rw [← hprod, hmul, hmul, hone, Matrix.mul_one, hδa _ _ hth] at e2
    change δ.1.map τ.1 * mat (dict h).2 ⟨τ.1, hτ⟩ = mat (dict (h * κ)).2 τ
    rw [e1, e2, ← Matrix.mul_assoc]
    rfl
  · obtain ⟨y, hy, ey⟩ := hlev a ha
    obtain ⟨z, hz, e⟩ := ht2 (finVec W (d.φ (dict h).1 (d.F.t (d.ik (dict h).1) (lev a)) : Fin W.rank → D.host.E))
      (finVec W (d.φ (dict (h * κ)).1 (d.F.t (d.ik (dict (h * κ)).1) a) : Fin W.rank → D.host.E)) _ _
      ⟨-y, neg_mem hy, flip_congr ey⟩
      (hm _ (GlobalTheory.ShortMoveIso.map_mem_half _ lev a ha)) (hm' a ha)
    obtain ⟨w, hw, e'⟩ := GlobalTheory.MarkCoset.finVec_div W l.M hM0
      (δ.1 *ᵥ (d.φ (dict h).1 (d.F.t (d.ik (dict h).1) (lev a)) : Fin W.rank → D.host.E) -
        (d.φ (dict (h * κ)).1 (d.F.t (d.ik (dict (h * κ)).1) a) : Fin W.rank → D.host.E)) z (by
        rw [← e, hδf]
        funext i
        exact TensorProduct.tmul_sub _ _ _)
    exact ⟨w, (hmem' w).2 (hw ▸ hz), sub_eq_iff_eq_add'.1 e'⟩
end GlobalTheory.FrameEquiv.LatMove
