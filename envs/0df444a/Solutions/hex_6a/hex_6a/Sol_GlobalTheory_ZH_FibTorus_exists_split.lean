-- Prove2me | solution 1 for GlobalTheory.ZH.FibTorus.exists_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:00:03.219963+00:00
-- url     : https://prove2.me/submissions/b47cbe27-81cd-476d-a1f5-20c6de19655b

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_4a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniqueIsRatio
import Definitions.hex_2c.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsClosedImmersionBySectionsOfSpan
import Definitions.hex_fd.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsClosedImmersionAbelianPartBundleStatement
import Definitions.hex_d2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsPartPartSec
import Definitions.hex_30.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_EqOfWeightEq
import Definitions.hex_67.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPureWeightSectionNeZeroAtStatement
import Definitions.hex_d3.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPointTranslatePure
import Definitions.hex_00.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisUniqueMinAndSumsSeparated
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIsPowGrpSplitTorus
import Definitions.hex_1c.hex_09.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_NonemptyTorusExtensionOfIsGt
import Definitions.hex_c6.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorusActionWeightedCharts
import Theorems.hex_f3.hex_c9.Thm_GlobalTheory_ZH_FibTorus_block
import Theorems.hex_6e.hex_93.Thm_GlobalTheory_ZH_FibTorus_isLin_comp
import Theorems.hex_d3.hex_1f.Thm_GlobalTheory_ZH_FibTorus_wt_lin
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_ZH_FibTorus_pure_lin
import Theorems.hex_1f.hex_e9.Thm_GlobalTheory_ZH_FibTorus_onlyShort_zero
import Theorems.hex_a7.hex_ca.Thm_GlobalTheory_ZH_FibTorus_pure_of_cls
import Theorems.hex_c3.hex_41.Thm_GlobalTheory_ZH_FibTorus_exists_isLin
import Theorems.hex_29.hex_5e.Thm_GlobalTheory_ZH_FibTorus_hasWt_ratio
import Theorems.hex_97.hex_05.Thm_GlobalTheory_ZH_FibTorus_stable_map
import Theorems.hex_52.hex_4a.Thm_GlobalTheory_ZH_FibTorus_hasWt_map
import Theorems.hex_fc.hex_e7.Thm_GlobalTheory_ZH_FibTorus_torusMap_comp_symm
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_f5.hex_11.Thm_GlobalTheory_ZH_FibTorus_exists_mem_of_isLin
import Theorems.hex_59.hex_1a.Thm_GlobalTheory_ZH_FibTorus_mem_basicOpen_ratio
import Theorems.hex_24.hex_ad.Thm_GlobalTheory_ZH_FibTorus_eq_top_of_points
import Theorems.hex_03.hex_11.Thm_GlobalTheory_T_exists_closedImmersion_abelianPart_bundle
import Theorems.hex_66.hex_12.Thm_GlobalTheory_T_exists_pureWeight_section_ne_zero_at
import Theorems.hex_1a.hex_9c.Thm_GlobalTheory_TorusTranslate_translate_le
import Theorems.hex_0e.hex_6c.Thm_GlobalTheory_ZH_FibPre_pure_zero
import Theorems.hex_bd.hex_54.Thm_GlobalTheory_ZH_SpanImm_immBy_of_span
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_f1.hex_9f.Thm_GlobalTheory_exists_basis_unique_min_and_sums_separated
import Theorems.hex_d0.hex_90.Thm_GlobalTheory_isSemiAbelian_of_isGt
import Theorems.hex_b2.hex_b6.Thm_GlobalTheory_realExtBilin_tmul
import Theorems.hex_b9.hex_81.Thm_GlobalTheory_realExt_tmul
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.realExtBilin_tmul
attribute [local simp] GlobalTheory.realExt_tmul



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.FibTorus
open GlobalTheory.ZJ
variable {k : Type} [Field k] (Φ : FibPre k)
namespace GlobalTheory.ZH.FibTorus
theorem _root_.solution : Out.Laws → Out.Laws2 → ∀ (k : Type) [Field k] [IsAlgClosed k] (Φ : FibPre k) (g N N' : ℕ) (q : QuadraticMap ℤ Φ.E.X ℝ) (J : Type) [Fintype J] (cls : J → Φ.E.X) (F F' : J → (Φ.H 1).Sec) (π : Φ.Pol N) (m : Matrix J J k) (Ch : GlobalTheory.ZJ.Charts Φ.G.left) (e : Ch.I ≃ J) (cl : Φ.E.X → Ch.Cl), Big g N N' → Φ.Good N q cls F → π.PB.g + Module.finrank ℤ Φ.E.X = g → IsUnit m.det → (∀ i, IsLin Φ.G.hom F (m i) (F' i)) → (∀ α β, cl α = cl β ↔ ∃ n, α = β + N • n) → cl 0 = Ch.c₀ → (∀ i j, m (e i) j ≠ 0 → Ch.wt i = cl (cls j)) → (∀ i, Ch.W i = nonzeroLocus (F' (e i.1)) ∧ ∀ j, IsRatio (F' (e j)) (F' (e i.1)) (Ch.W i) (Ch.r i j)) → ∃ c : Fin (Module.finrank ℤ Φ.E.X) → Ch.Cl, GlobalTheory.ZJ.Charts.Split (H := Φ.G) Ch c := by
  intro hL hL2 k _ _ Φ g N N' q J _ cls F F' π m Ch e cl hB hG hg hm hlin hcl hc₀ hwt hW
  have : Fintype Ch.I := Fintype.ofFinite _
  obtain ⟨b, hb, -⟩ := exists_basis_unique_min_and_sums_separated Φ.E.X q hG.pos _ g N N' _ rfl (by omega)
    hB.lll hB.sep
  have h0 : OnlyShort q N 0 := onlyShort_zero hG.pos (by have := hB.four; omega)
  have hb' : ∀ n, OnlyShort q N (b n) := fun n x hx => (hb n x hx).1
  have pure : ∀ α, OnlyShort q N α → ∀ i, Ch.wt i = cl α → Φ.Pure α (F' (e i)) := fun α hα i hi =>
    pure_lin Φ (hlin _) fun j hj => pure_of_cls hG hα ((hcl _ _).1 (hi.symm.trans (hwt i j hj)))
  have span : ∀ α, OnlyShort q N α → ∀ c, cl α = c → ∀ φ : (Φ.H 1).Sec, Φ.Pure α φ →
      ∃ a : {i // Ch.wt i = c} → k, IsLin Φ.G.hom (fun i : {i // Ch.wt i = c} => F' (e i.1)) a φ := by
    intro α hα c hc φ hφ
    obtain ⟨a, ha, hl⟩ := exists_isLin hG hα hφ
    obtain ⟨a', ha'⟩ := block m hm e Ch.wt (fun j => cl (cls j)) hwt c a
      fun j hj => ((hcl _ _).2 (ha j hj)).symm.trans hc
    exact ⟨a', isLin_comp (F := F) (m := fun (i : {i // Ch.wt i = c}) j => m (e i.1) j) (fun i => hlin (e i.1)) ha' hl⟩
  have pure0 : ∀ i : {i // Ch.wt i = Ch.c₀}, Φ.Pure 0 (F' (e i.1)) := fun i => pure 0 h0 _ (i.2.trans hc₀.symm)
  choose s hs₁ hs₂ hs₃ using fun i => (FibPre.pure_zero k Φ).2 _ (pure0 i)
  have hs : ImmBy Φ.E.B.hom Φ.N₀ s Set.univ := by
    obtain ⟨n, t, ht⟩ := GlobalTheory.T.exists_closedImmersion_abelianPart_bundle hL hL2 k Φ N hB.four π
    have := Φ.E.isAbelian.proper
    refine SpanImm.immBy_of_span k _ _ _ Φ.isLB _ _ t s ht fun i => ?_
    obtain ⟨φ, hφ, hw⟩ := (FibPre.pure_zero k Φ).1 (t i)
    obtain ⟨a, ha⟩ := span 0 h0 _ hc₀ φ hφ
    refine ⟨a, fun l => ?_⟩
    rw [← hw, wt_lin Φ ha]
    simp only [hs₁]
  let f : Φ.E.X ≃+ (Fin (Module.finrank ℤ Φ.E.X) → ℤ) := b.equivFun.toAddEquiv
  have hf : ∀ n, f.toAddMonoidHom (b n) = Pi.single n 1 := fun n => by
    ext n'
    simp [f, Pi.single_apply, Finsupp.single_apply, eq_comm]
  have := Φ.D.i_hom
  have := SplitTorusPow.isMonHom_torusMap (S := Sp k) f.toAddMonoidHom
  refine ⟨fun n => cl (b n), (isSemiAbelian_of_isGt _ Φ.E Φ.G ⟨Φ.D⟩).geomConnected,
    SplitTorusPow.torusMap (Sp k) f.toAddMonoidHom ≫ Φ.D.i, inferInstance, fun a => ?_, fun a j hj => ?_,
    fun a j n hj => ?_, fun n x => ?_, fun a u hu => ?_⟩
  · refine stable_map _ ?_
    rw [(hW a).1, hs₃]
    exact fun Y t g => TorusTranslate.translate_le Φ.D t g _
  · have := hasWt_map f.toAddMonoidHom (hasWt_ratio Φ (pure0 ⟨j, hj⟩) (pure0 a) (hW a).1.le ((hW a).2 j))
    rwa [map_zero] at this
  · have := hasWt_map f.toAddMonoidHom (hasWt_ratio Φ (pure _ (hb' n) j hj) (pure0 a) (hW a).1.le ((hW a).2 j))
    rwa [hf] at this
  · have hU := eq_top_of_points Φ (⨆ j : {i // Ch.wt i = cl (b n)}, nonzeroLocus (F' (e j.1))) fun y => by
      obtain ⟨φ, hφ, hy⟩ := GlobalTheory.T.exists_pureWeight_section_ne_zero_at hL hL2 k Φ N hB.four π (b n) y
      obtain ⟨a, ha⟩ := span _ (hb' n) _ rfl φ hφ
      exact fun z hz => TopologicalSpace.Opens.mem_iSup.2 (exists_mem_of_isLin ha (hy hz))
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 (hU.ge (show x ∈ ⊤ from trivial))
    obtain ⟨a, ha⟩ := TopologicalSpace.Opens.mem_iSup.1 (Ch.cover.ge (show x ∈ ⊤ from trivial))
    exact ⟨a, j.1, j.2, mem_basicOpen_ratio ((hW a).2 j.1) ha hj⟩
  · have hu' := hasWt_map f.symm.toAddMonoidHom hu
    rw [← Category.assoc, torusMap_comp_symm, Category.id_comp, map_zero] at hu'
    refine Subring.closure_mono (Set.union_subset_union_right _ ?_)
      (gen Φ hs hs₂ a ((hW a).1.trans (hs₃ a)) (hW a).1.le (r := fun j => Ch.r a j.1) (fun j => (hW a).2 j.1) hu')
    rintro _ ⟨j, rfl⟩
    exact ⟨j.1, j.2, rfl⟩
end GlobalTheory.ZH.FibTorus
