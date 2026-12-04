-- Prove2me | solution 1 for GlobalTheory.DegAsm.trip_of_terms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T15:20:18.543647+00:00
-- url     : https://prove2.me/submissions/08a44a8c-e4e6-4425-b9ab-152dbd5abca7

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_0a.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AdaptSelf
import Definitions.hex_60.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsHermIsometryGraphModScalarFlagPairIota
import Definitions.hex_13.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagFramesSameGradedDefinitePartLatticeEq
import Definitions.hex_83.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EmbeddedDatumOfTermDefiniteSpaceStatement
import Definitions.hex_91.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsDefiniteSpaceIsometryOfAdaptedPairStatement
import Definitions.hex_a4.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TripOfTerms
import Theorems.hex_d3.hex_6a.Thm_GlobalTheory_DegAsm_TermPair_perp_lift
import Theorems.hex_2e.hex_85.Thm_GlobalTheory_DegAsm_TermPair_mem_X_iff
import Theorems.hex_f2.hex_17.Thm_GlobalTheory_DegAsm_TermPair_mem_smul_iff
import Theorems.hex_c7.hex_be.Thm_GlobalTheory_DegAsm_TermPair_mem_graph
import Theorems.hex_ab.hex_17.Thm_GlobalTheory_DegAsm_TermPair_geom
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_66.hex_fe.Thm_Formalism_HermitianLatticeCounting_P_X_iso
import Theorems.hex_4a.hex_d1.Thm_Formalism_HermitianLatticesTheory_genusBasic_gmap_inv
import Theorems.hex_cf.hex_9e.Thm_Formalism_HermitianLatticesTheory_genusBasic_gmap_mul
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_32.Thm_GlobalTheory_DegAsm_adapt_invariants
import Theorems.hex_70.hex_b0.Thm_GlobalTheory_DegCnt_Compl_key
import Theorems.hex_5d.hex_58.Thm_GlobalTheory_DegCnt_IdealPow_mul_mem
import Theorems.hex_11.hex_36.Thm_GlobalTheory_DegCnt_InnerLat_X_iso
import Theorems.hex_d9.hex_0f.Thm_GlobalTheory_HermLat_mem_isomGrp
import Theorems.hex_79.hex_b9.Thm_GlobalTheory_ModIdent_X_iso
import Theorems.hex_ec.hex_15.Thm_GlobalTheory_ModIdent_gsmul_mem
import Theorems.hex_c4.hex_60.Thm_GlobalTheory_ModIdent_isAdm_symm
import Theorems.hex_a5.hex_b0.Thm_GlobalTheory_ModIdent_mem_smulLat
import Theorems.hex_c5.hex_3c.Thm_GlobalTheory_ModIdent_orth_of_mem_X
import Theorems.hex_b6.hex_5b.Thm_GlobalTheory_T_embeddedDatum_of_term_definiteSpace
import Theorems.hex_0c.hex_aa.Thm_GlobalTheory_T_exists_definiteSpace_isometry_of_adapted_pair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt GlobalTheory.DegAsm
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegAsm
open GlobalTheory.ModIdent TermPair
namespace GlobalTheory.DegAsm
theorem _root_.solution : ∀ (K V W : Type) [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W] (H : HermSpace K V) (HW : HermSpace K W) (e : W →ₗ[K] V), Formalism.HermitianLatticesTheory.IsCMUnram K → ∀ (r : ℕ), ∀ (F G G' : FlagD H r) (𝔡 : Ideal (𝓞 K)) (N N' : NF H r) (g : ℕ) (Λ Λ' : Submodule (𝓞 K) V) (γ γ' : V ≃ₗ[K] V) (h h' : W ≃ₗ[K] W), 1 ≤ g → IsEmb F HW e → Adapt F G 𝔡 N → Adapt F G' 𝔡 N' → N.IsTerm g Λ → N'.IsTerm g Λ → γ ∈ isomGrp H → γ' ∈ isomGrp H → (∀ a, G.e a = γ (F.e a) ∧ G'.e a = γ' (F.e a)) → γ • Λ' = Λ → γ' • Λ' = Λ → IsH F G e γ h → IsH F G' e γ' h' → (∀ x ∈ Λ ⊓ rs (𝓞 K) (perp H F.X), γ' (γ.symm x) - x ∈ smulLat (g : 𝓞 K) Λ ⊔ (Λ ⊓ rs (𝓞 K) F.X)) → (datOf F G e g Λ, datOf F G' e g Λ, h * h'⁻¹) ∈ Trip HW g (lat0 F e Λ) r (N.gI g Λ) (N'.gI g Λ) := by
  intro K V W _ _ _ _ _ _ _ _ _ _ _ _ _ H HW e hK r F G G' 𝔡 N N' g Λ Λ' γ γ' h h' hg he hN hN' hT hT' hγ hγ' hE
    hΛ hΛ' hh hh' hβ
  obtain ⟨k, hk, -, hku, hkl⟩ := GlobalTheory.T.exists_definiteSpace_isometry_of_adapted_pair K V W H HW e hK r F G 𝔡 N γ he hN hγ fun a => (hE a).1
  obtain ⟨k', hk', -, hku', hkl'⟩ := GlobalTheory.T.exists_definiteSpace_isometry_of_adapted_pair K V W H HW e hK r F G' 𝔡 N' γ' he hN' hγ' fun a => (hE a).2
  obtain rfl := hku h hh
  obtain rfl := hku' h' hh'
  have d1 := hkl g Λ'
  have d2 := hkl' g Λ'
  rw [hΛ] at d1
  rw [hΛ'] at d2
  obtain ⟨⟨hU, hF, hG⟩, hA⟩ :=
    ((adapt_invariants K V H hK r F G 𝔡 N hN).2.2.2.2.2.2.2.2 g Λ).1.1 hT
  have hA' : IsAdm G F Λ (g : 𝓞 K) := by
    refine isAdm_symm (fun a => ?_) hA
    refine Fin.lastCases ?_ (fun b => ?_) a
    · rw [hF.2, hG.2]
    · rw [hF.1, hG.1]
  have key : ∀ w : W, ∀ x ∈ Λ', e w - x ∈ F.X → ∃ n ∈ Λ, γ' x - γ x - (g : K) • n ∈ F.X := by
    intro w x hx hw
    have hxΛ : γ x ∈ Λ := hΛ ▸ (mem_smul_iff γ Λ' x).2 hx
    have hp : ∀ u ∈ G.X, H.B u (γ x) = 0 := by
      intro u hu
      obtain ⟨u, rfl⟩ := γ.surjective u
      rw [mem_X_iff fun a => (hE a).1] at hu
      rw [(mem_isomGrp H γ).1 hγ]
      have a1 := X_iso F hu hw
      have a2 := orth_of_mem_X F (fun b => (he.2 (e w)).2 (Submodule.mem_sup_left ⟨w, rfl⟩) b.castSucc) hu
      rw [map_sub, a2] at a1
      simpa using a1
    obtain ⟨m, hm, hmp⟩ := perp_lift hg hU hA' hxΛ hp
    obtain ⟨s, hs, t, ⟨-, ht⟩, hst⟩ := Submodule.mem_sup.1 (hβ _ ⟨Λ.sub_mem hxΛ (gsmul_mem g hm), hmp⟩)
    obtain ⟨n, hn, rfl⟩ := (mem_smulLat g Λ s).1 hs
    have hm' : γ' (γ.symm m) ∈ Λ := by
      rw [← hΛ', mem_smul_iff, ← mem_smul_iff γ, hΛ]
      simpa using hm
    refine ⟨n + γ' (γ.symm m) - m, Λ.sub_mem (Λ.add_mem hn hm') hm, ?_⟩
    have ht : t ∈ F.X := ht
    convert ht using 1
    simp only [map_sub, map_smul, LinearEquiv.symm_apply_apply] at hst
    rw [smul_sub, smul_add, eq_sub_of_add_eq' hst]
    abel
  refine ⟨(GlobalTheory.T.embeddedDatum_of_term_definiteSpace K V W H HW e hK r F G 𝔡 N g Λ hg he hN hT).1,
    (GlobalTheory.T.embeddedDatum_of_term_definiteSpace K V W H HW e hK r F G' 𝔡 N' g Λ hg he hN' hT').1, mul_mem hk (inv_mem hk'), ?_, fun y v => ?_⟩
  · show imLat (h * h'⁻¹) (datOf F G' e g Λ).1 = (datOf F G e g Λ).1
    rw [d1, d2]
    unfold imLat
    rw [Formalism.HermitianLatticesTheory.genusBasic_gmap_mul, Formalism.HermitianLatticesTheory.genusBasic_gmap_inv]
  · obtain ⟨w, rfl⟩ := h'.surjective y
    have e1 := mem_graph he (geom hK hN).1 (geom hK hN).2 (fun a => (hE a).1) hh g Λ' w v
    have e2 := mem_graph he (geom hK hN').1 (geom hK hN').2 (fun a => (hE a).2) hh' g Λ' w v
    rw [hΛ] at e1
    rw [hΛ'] at e2
    have e3 : (h * h'⁻¹) (h' w) = h w := by simp
    show (h' w, v) ∈ (datOf F G' e g Λ).2 ↔ ((h * h'⁻¹) (h' w), v) ∈ (datOf F G e g Λ).2
    rw [e3, e1, e2]
    constructor
    · rintro ⟨x, hx, m, hm, h1, h2⟩
      obtain ⟨n, hn, h3⟩ := key w x hx h1
      refine ⟨x, hx, m + n, Λ.add_mem hm hn, h1, ?_⟩
      have := F.X.add_mem h2 h3
      convert this using 1
      rw [smul_add]; abel
    · rintro ⟨x, hx, m, hm, h1, h2⟩
      obtain ⟨n, hn, h3⟩ := key w x hx h1
      refine ⟨x, hx, m - n, Λ.sub_mem hm hn, h1, ?_⟩
      have := F.X.sub_mem h2 h3
      convert this using 1
      rw [smul_sub]; abel
end GlobalTheory.DegAsm
