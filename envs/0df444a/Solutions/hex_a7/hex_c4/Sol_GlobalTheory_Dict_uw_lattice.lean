-- Prove2me | solution 1 for GlobalTheory.Dict.uw_lattice
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:39:15.952209+00:00
-- url     : https://prove2.me/submissions/4b214c55-abe8-445a-a586-47fed8a03e35

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_cf.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_LatticeSpanMembership
import Definitions.hex_03.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CmTypeLetterFrameColumnDictionary
import Definitions.hex_5e.hex_49.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HermFormConjDiag
import Definitions.hex_61.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ContinuousRmulPair
import Definitions.hex_8d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_UniformisationComponentLatticesMarkings
import Theorems.hex_ee.hex_00.Thm_GlobalTheory_FrameUnif_exists_letter_equiv
import Theorems.hex_15.hex_76.Thm_GlobalTheory_Dict_UWLat_selfD_of_unimod
import Theorems.hex_d7.hex_5a.Thm_GlobalTheory_ThFr_per_apply
import Theorems.hex_c3.hex_5c.Thm_GlobalTheory_Dict_UWLat_not_opposite
import Theorems.hex_66.hex_b8.Thm_GlobalTheory_frames_isConnected
import Theorems.hex_b9.hex_17.Thm_GlobalTheory_Dict_UWLat_exists_pos_form
import Theorems.hex_76.hex_08.Thm_GlobalTheory_Dict_UWLat_isMark_of
import Theorems.hex_23.hex_ce.Thm_GlobalTheory_Relab_relab_good
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory.Dict.UWLat
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Geo.Tor.Level H) (Xo : Moduli Dw l) (c : Coeff l) (σ : c.F →+* ℂ) (r : ℕ) (U : Unf Xo c σ r), GoodEmb c σ → IsUnf U → 1 ≤ r → ∀ (W : UW U) (k : U.Comp), (U.X k).κ0 = 2 * (U.X k).ξ0 ∧ SelfD (U.X k) (U.X k).Λ ∧ IsMark l (U.X k).Λ (W.mark k) ∧ r = (W.F.Di (W.ik k)).p + (W.F.Di (W.ik k)).q ∧ Function.Injective (W.emb k) ∧ Submodule.span E (Set.range (W.emb k)) = ⊤ ∧ ∀ a b, (((W.F.Di (W.ik k)).EF a b : ℤ) : ℚ) = EF (U.X k) (W.emb k a) (W.emb k b) := by
  intro E _ _ _ H Dw l Xo c σ r U hσ hU hr W k
  have tracePairing (u v : Fin r → E) : EF (U.X k) u v = Algebra.trace ℚ E (-((U.X k).κ0 / 2) * herm (U.X k).Gm u v) := rfl
  obtain ⟨hrank, htype, -⟩ := hU
  obtain ⟨hp0, hty⟩ := htype k
  obtain ⟨hbij, hrt, -, -⟩ := GlobalTheory.Relab.relab_good E H l c σ hσ
  obtain ⟨hp, hq⟩ := W.F.sig (W.ik k)
  have hemb : ∀ a, W.emb k a = (W.φ k a : Fin r → E) := fun _ => rfl
  have hrange : ∀ v, v ∈ (U.X k).Λ ↔ ∃ a, W.emb k a = v := fun v =>
    ⟨fun hv => ⟨(W.φ k).symm ⟨v, hv⟩, by rw [hemb, LinearEquiv.apply_symm_apply]⟩,
      fun ⟨a, ha⟩ => ha ▸ (W.φ k a).2⟩
  have hinj : Function.Injective (W.emb k) := fun a b hab => (W.φ k).injective (Subtype.ext hab)
  have hκ : (U.X k).κ0 = 2 * (U.X k).ξ0 := by
    refine (U.X k).κ0_xi.resolve_right fun hκ => ?_
    obtain ⟨x, hx⟩ := (GlobalTheory.frames_isConnected E r (U.X k)).nonempty
    obtain ⟨P, hP, ⟨-, -, -, hspan, A, -, hA, hAE⟩, -⟩ := W.pt k ⟨x, hx⟩
    obtain ⟨f, hf⟩ := FrameUnif.exists_letter_equiv (U.X k).Ψ (U.X k).cmType Dw.p Dw.q r hrank (relab c σ) hbij
      Dw.mult
      (fun τ h => by unfold Datum.mult; rw [if_pos ((hrt τ).1 ((hty _).1 h))])
      (fun τ h => by unfold Datum.mult; rw [if_neg (fun h' => h ((hty _).2 ((hrt τ).2 h')))])
    let idx : Fin W.g ≃ (U.X k).Ψ × Fin r := W.e.trans f
    have hper : ∀ a, P a = pv (U.X k) idx x (W.emb k a) := by
      intro a
      funext j
      rw [hP, ← hemb]
      have h := hf (W.e j)
      change _ = per (U.X k) x (W.emb k a) (f (W.e j))
      generalize f (W.e j) = t at h ⊢
      obtain ⟨⟨τ, hτ⟩, ⟨n, hn⟩⟩ := t
      dsimp only at h ⊢
      rw [← hp0] at h
      rw [per_apply]
      dsimp only
      rcases h with ⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl, d⟩
      · rw [if_neg (by omega)]
        unfold perFr
        rw [dif_pos a, dif_pos hn]
      · rw [if_pos (by omega)]
        unfold perFr
        rw [dif_neg a, dif_pos (show conjEmb (relab c σ (W.e j).1) ∈ (U.X k).Ψ from hτ), dif_pos hn]
        rfl
    obtain ⟨B, hB, hBE⟩ := exists_pos_form (U.X k) idx hx
    haveI : Nonempty (Fin W.g) := by
      obtain ⟨τ₀⟩ : Nonempty (E →+* ℂ) := inferInstance
      obtain ⟨τ, hτ⟩ : ∃ τ, τ ∈ (U.X k).Ψ := by
        by_cases h : ComplexEmbedding.conjugate τ₀ ∈ (U.X k).Ψ
        · exact ⟨_, h⟩
        · exact ⟨τ₀, ((U.X k).cmType τ₀).2 h⟩
      exact ⟨idx.symm (⟨τ, hτ⟩, ⟨0, hr⟩)⟩
    refine not_opposite P hspan A B hA hB fun a b => ?_
    rw [hAE, hper, hper, hBE]
    have h1 := W.isom k a b
    have h2 : EF (U.X k) (W.emb k a) (W.emb k b) = -(((W.F.Di (W.ik k)).EF a b : ℤ) : ℚ) := by
      rw [h1, tracePairing, ← map_neg, hκ, hemb, hemb]
      congr 1; ring
    rw [h2]; simp
  have hE : ∀ a b, (((W.F.Di (W.ik k)).EF a b : ℤ) : ℚ) = EF (U.X k) (W.emb k a) (W.emb k b) := by
    intro a b
    rw [W.isom, tracePairing, hκ, hemb, hemb]
    congr 1; ring
  refine ⟨hκ, selfD_of_unimod _ _ _ hrange hE,
    isMark_of Dw _ l _ _ hinj hrange _ (W.F.t_inj _) (W.F.t_surj _), by rw [hp, hq, hrank], hinj, ?_, hE⟩
  have : Set.range (W.emb k) = ((U.X k).Λ : Set (Fin r → E)) := by
    ext v; exact (hrange v).symm
  rw [this]; exact (U.X k).Λ_span
