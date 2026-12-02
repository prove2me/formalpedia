-- Prove2me | solution 1 for PositivityTheory.Xgn.t_fam_good2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:24:08.28568+00:00
-- url     : https://prove2.me/submissions/04a6d187-b0ee-4cdc-b2ac-2708bb6c069a

import Mathlib
import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_de.hex_28.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeFamilyModelBundlesStatement
import Definitions.hex_6f.hex_30.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeGoodBaseChangeStatement
import Definitions.hex_49.hex_fd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XChartNoethFrac
import Definitions.hex_49.hex_62.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XFamConstr
import Definitions.hex_17.hex_bf.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ImageLatticeBaseChange
import Definitions.hex_57.hex_ec.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_KernelLatticeBaseChange
import Definitions.hex_38.hex_d8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSummandOfQuot
import Definitions.hex_53.hex_67.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XDotdualBc
import Definitions.hex_c2.hex_60.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_SmulMemSpan
import Theorems.hex_c0.hex_5b.Thm_PositivityTheory_Xgn_A_fam_good2_map_spanOver
import Theorems.hex_cd.hex_e1.Thm_PositivityTheory_Xgn_A_fam_good2_bc_self
import Theorems.hex_d7.hex_d2.Thm_PositivityTheory_Xgn_A_fam_good2_bc_self_prod
import Theorems.hex_38.hex_ae.Thm_PositivityTheory_Xgn_A_fam_good2_gens
import Theorems.hex_78.hex_e7.Thm_PositivityTheory_Xgn_A_fam_good2_annSub_min
import Theorems.hex_90.hex_2b.Thm_PositivityTheory_Xgn_A_fam_good2_kk_min
import Theorems.hex_f8.hex_7f.Thm_PositivityTheory_Xgn_A_fam_good2_injective
import Theorems.hex_fc.hex_b1.Thm_PositivityTheory_Xgn_A_fam_good2_charData
import Theorems.hex_bb.hex_a3.Thm_PositivityTheory_Xgn_A_fam_good2_gens_kk
import Theorems.hex_ce.hex_8c.Thm_PositivityTheory_Xgn_A_fam_good2_gens_step
import Theorems.hex_53.hex_19.Thm_PositivityTheory_Xgn_A_fam_good2_gens_im
import Theorems.hex_a7.hex_0d.Thm_GlobalTheory_T_lattice_family_model_bundles
import Theorems.hex_56.hex_32.Thm_GlobalTheory_T_lattice_good_base_change
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_bc.hex_db.Thm_PositivityTheory_Xgn_A_fam_constr_fam_map
import Theorems.hex_1f.hex_f4.Thm_PositivityTheory_Xgn_image_lattice_base_change
import Theorems.hex_39.hex_fd.Thm_PositivityTheory_Xgn_kernel_lattice_base_change
import Theorems.hex_13.hex_84.Thm_PositivityTheory_Xgn_summand_iff_locFree_quot
import Theorems.hex_8f.hex_63.Thm_PositivityTheory_Xgn_t_chart_noeth_frac
import Theorems.hex_84.hex_1b.Thm_PositivityTheory_Xgn_t_fam_constr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg restrictChart fnField ck rootNum SameGeneric LatLE IsPull IsPullBC)
open PositivityTheory.Xgn.A_fam_good2
namespace PositivityTheory.Xgn
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (Ω : Type) [Field Ω] [Algebra O Ω] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (x : (Σ k, ι k) → Ω) (d : ℕ), GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.IsModelOver O (mcIdeal O x) d → fnField O x = ⊤ → ∀ {F : Type} [Zero F] [One F] [Fintype F] {n : ℕ} {Sg : Type} [Fintype Sg] {r s : Sg → ℕ} (p : ℕ), p.Prime → ∀ (w : O) (χ : Sg → F → O) (φ : Equiv.Perm Sg) (D : (∀ k, ι k) → LieLatticeData Ω F n Sg r s), IsLatticeFamily O x p w χ φ D → (∀ c, mseg x c ≠ 0 → (D c).Good₁ (chartRing O (mseg x) c) p (fun τ a => algebraMap O Ω (χ τ a))) → (∀ c, mseg x c ≠ 0 → ∀ τ, mulLat (algebraMap O Ω w) (stdLat (chartRing O (mseg x) c) _) ≤ (D c).af (chartRing O (mseg x) c) p (fun a => algebraMap O Ω (χ τ a))) → ∃ (K' : Type) (_ : Fintype K') (_ : DecidableEq K') (ι' : K' → Type) (_ : ∀ k, Fintype (ι' k)) (z : (Σ k, ι' k) → Ω), GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.IsModelOver O (mcIdeal O (joinCoord x z)) d ∧ (∀ c, mseg (joinCoord x z) c ≠ 0 → (pullFamily O x z D c).Good₂ (chartRing O (mseg (joinCoord x z)) c) p (fun τ a => algebraMap O Ω (χ τ a))) := by
  intro O _ _ _ Ω _ _ K _ _ ι _ x d hx hfn F _ _ _ n Sg _ r s p hp w χ φ D hD hG haf
  classical
  have hinj := injective hx
  obtain ⟨hno, -, hch⟩ := PositivityTheory.Xgn.t_chart_noeth_frac O Ω K ι x
  have hχ := charData hinj p hp w χ hD.char
  have hfam := (PositivityTheory.Xgn.t_fam_constr O Ω K ι x hinj p hp w χ φ D hD).2
  have hfr := fun c hc τ => ((GlobalTheory.T.lattice_good_base_change (D c) _ p _ _ (hχ _) (hD.base c hc) (hG c hc)).1 τ).1
  let I : Type := Sg ⊕ (Sg × Fin (n + 1)) ⊕ (Sg × Fin (n + 1)) ⊕ (Sg × Fin n) ⊕ Sg
  let M : I → ModuleCat.{0} Ω := fun j => match j with
    | .inl _ => ModuleCat.of Ω (Fin n → Ω)
    | .inr (.inl q) => ModuleCat.of Ω ((Fin n → Ω) ⧸ annSub Ω n q.2)
    | .inr (.inr (.inl q)) => ModuleCat.of Ω (Fin (r q.1) → Ω)
    | .inr (.inr (.inr (.inl q))) => ModuleCat.of Ω (Fin (r q.1) → Ω)
    | .inr (.inr (.inr (.inr τ))) => ModuleCat.of Ω (Fin (s τ) → Ω)
  let Γ : ∀ j, (∀ k, ι k) → AddSubgroup (M j) := fun j => match j with
    | .inl τ => fun c => (D c).af (chartRing O (mseg x) c) p (fun a => algebraMap O Ω (χ τ a))
    | .inr (.inl q) => fun c => ((D c).af (chartRing O (mseg x) c) p
        (fun a => algebraMap O Ω (χ q.1 a))).map (annSub Ω n q.2).mkQ.toAddMonoidHom
    | .inr (.inr (.inl q)) => fun c => (D c).kk q.1 q.2
    | .inr (.inr (.inr (.inl q))) => fun c =>
        ((D c).stepGraph q.1 (fun a => algebraMap O Ω (χ q.1 a)) q.2).map (AddMonoidHom.snd _ _)
    | .inr (.inr (.inr (.inr τ))) => fun c =>
        (D c).imH (chartRing O (mseg x) c) p τ (fun a => algebraMap O Ω (χ τ a))
  obtain ⟨K', hK, hK', ι', hι', z, hz, hfree⟩ := GlobalTheory.T.lattice_family_model_bundles O Ω K ι x d hx hfn I
    (fun j => Module.finrank Ω (M j)) (fun j => M j) Γ (by
      rintro (τ | q | q | q | τ)
      · exact ⟨rfl, (hfam τ).1, fun c hc => gens _ (hno c) (hfr c hc τ) LinearMap.id Function.surjective_id
          _ (hfr c hc τ).1 (fun v hv => ⟨v, hv, rfl⟩) one_ne_zero fun e he => (one_smul Ω e).symm ▸ he⟩
      · have h := A_fam_constr.fam_map (hfam q.1).1 (annSub Ω n q.2).mkQ.toAddMonoidHom
          fun a v => (annSub Ω n q.2).mkQ.map_smul a v
        exact ⟨rfl, h, fun c hc => gens _ (hno c) (hfr c hc q.1) (annSub Ω n q.2).mkQ
          (Submodule.mkQ_surjective _) _ (h.1 c hc) (fun v hv => hv) one_ne_zero
          fun e he => ⟨e, he, (one_smul Ω _).symm⟩⟩
      · have h := (hfam q.1).2.2.1 q.2
        exact ⟨rfl, h, fun c hc => gens_kk (D c) _ (hno c) p _ _ (hχ _) (hD.base c hc) _ _ (h.1 c hc)⟩
      · have h := A_fam_constr.fam_map ((hfam q.1).2.1 q.2).2 (AddMonoidHom.snd _ _) fun a v => rfl
        exact ⟨rfl, h, fun c hc => gens_step (D c) _ (hno c) p _ _ (hχ _) (hD.base c hc) _ _ (h.1 c hc)⟩
      · have h := ((hfam τ).2.2.2.2 hG).2
        exact ⟨rfl, h, fun c hc => gens_im (D c) _ (hno c) p _ _ (hχ _) (hD.base c hc) _ (h.1 c hc)⟩)
  refine ⟨K', hK, hK', ι', hι', z, hz, fun c hc => ?_⟩
  obtain ⟨hc1, hle⟩ := (hch K' ι' z).2 c hc
  have hB := hD.base _ hc1
  have hG1 := hG _ hc1
  have e1 := fun τ => (((GlobalTheory.T.lattice_good_base_change _ _ p _ _ (hχ _) hB hG1).2 Ω _ hle).2 τ).1
  have e2 := PositivityTheory.Xgn.kernel_lattice_base_change _ _ p _ _ (hχ _) hB hG1 Ω _ hle
  have e3 := PositivityTheory.Xgn.image_lattice_base_change _ _ p _ _ (hχ _) hB hG1 (haf _ hc1) Ω _ hle
  simp only [bc_self, bc_self_prod, Algebra.algebraMap_self_apply] at e1 e2 e3
  unfold pullFamily
  refine ⟨fun τ i => ?_, fun τ i => ?_, fun τ i => ?_, fun τ => ?_⟩
  · rw [e1, ← annSub_min]
    refine (PositivityTheory.Xgn.summand_iff_locFree_quot _ _ _ (Module.finrank Ω ((Fin n → Ω) ⧸ annSub Ω n (min i n))) _
      (hfree (.inl τ) c hc)).1 ?_
    rw [map_spanOver]
    exact hfree (.inr (.inl (τ, ⟨min i n, by omega⟩))) c hc
  · have h := hfree (.inr (.inr (.inl (τ, ⟨min i n, by omega⟩)))) c hc
    change LocFree _ (Module.finrank Ω (Fin (r τ) → Ω)) _ at h
    rw [Module.finrank_fin_fun] at h
    rw [← kk_min, (e2 τ).1]
    exact h
  · rw [(e2 τ).2]
    have h := hfree (.inr (.inr (.inr (.inl (τ, i))))) c hc
    have e := map_spanOver (chartRing O (mseg (joinCoord x z)) c)
      ((D (restrictChart c)).stepGraph τ (fun a => algebraMap O Ω (χ τ a)) i : Set _)
      (LinearMap.snd Ω Ω (Fin (r τ) → Ω))
    change LocFree _ (Module.finrank Ω (Fin (r τ) → Ω)) _ at h
    rw [Module.finrank_fin_fun] at h
    exact e.symm ▸ h
  · have h := hfree (.inr (.inr (.inr (.inr τ)))) c hc
    change LocFree _ (Module.finrank Ω (Fin (s τ) → Ω)) _ at h
    rw [Module.finrank_fin_fun] at h
    rw [e3]
    exact h
end PositivityTheory.Xgn
