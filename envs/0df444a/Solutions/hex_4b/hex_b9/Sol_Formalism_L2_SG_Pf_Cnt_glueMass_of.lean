-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.glueMass_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T08:39:22.258702+00:00
-- url     : https://prove2.me/submissions/2a2bc52f-b829-4f46-b5d6-aa445a55f256

import Definitions.hex_69.hex_18.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_JordanExists
import Definitions.hex_dd.hex_f7.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsRepsOfCover
import Definitions.hex_a1.hex_38.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsSmulMem
import Definitions.hex_b5.hex_62.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_InvMemLocROfUnimod
import Definitions.hex_04.hex_a9.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_FiniteRepSetOfOrtho
import Definitions.hex_0d.hex_a0.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IsomAct
import Definitions.hex_cb.hex_55.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NondegenerateOnOrthCompl
import Theorems.hex_fc.hex_1c.Thm_Formalism_L2_SG_Pf_G9_tprod_nat_ne_zero
import Theorems.hex_5b.hex_71.Thm_Formalism_L2_SG_Pf_G9_gmap_cutW
import Theorems.hex_a9.hex_52.Thm_Formalism_L2_SG_Pf_G9_gmap_cutU
import Theorems.hex_e1.hex_f7.Thm_Formalism_L2_SG_Pf_G9_gmap_eq_self
import Theorems.hex_99.hex_50.Thm_Formalism_L2_SG_Pf_G9_cut_isLatIn
import Theorems.hex_17.hex_b2.Thm_Formalism_L2_SG_Pf_G9_integral_of_unimod
import Theorems.hex_fa.hex_73.Thm_Formalism_L2_SG_Pf_G9_card_stab
import Theorems.hex_7b.hex_ae.Thm_Formalism_L2_SG_Pf_G9_finite_stab
import Theorems.hex_0b.hex_e2.Thm_Formalism_L2_SG_Pf_G9_nondegOn_U
import Theorems.hex_e1.hex_44.Thm_Formalism_L2_SG_Pf_G9_nondegenerate_on_orth_compl
import Theorems.hex_ea.hex_0f.Thm_Formalism_L2_SG_Pf_G9_vJof_eq_of_jordan
import Theorems.hex_8b.hex_c7.Thm_Formalism_L2_SG_Pf_G9_vJ_cJ_eq
import Theorems.hex_4c.hex_9d.Thm_Formalism_HermitianLatticesTheory_isomAct
import Theorems.hex_25.hex_f1.Thm_Formalism_HermitianLattices_Ext_L3_BallB_IsStep_change
import Theorems.hex_f7.hex_62.Thm_Formalism_HermitianLattices_Ext_L3_LocalizedFibreSets_gmap_locF
import Theorems.hex_af.hex_a6.Thm_Formalism_HermitianLattices_Ext_L3_OrbSum_exists_reps_of_cover
import Theorems.hex_5c.hex_5b.Thm_Formalism_HermitianLattices_Ext_L3_OrbSum_sum_orbits_on
import Theorems.hex_c3.hex_7a.Thm_Formalism_HermitianLattices_Ext_L3_VecSplit_card_stab


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt
open Formalism.HermitianLattices.Ext.L3
open scoped Formalism.L2.SG.Pf.G9
namespace Formalism.L2.SG.Pf.Cnt
theorem _root_.solution (h1 : JordanExists) (h2 : JordanInv) (h6 : GlueLoc) (h8 : GlueProd)
    (hG : GenusMassW) : GlueMass := by
  intro K F V _ _ _ _ _ _ _ _ _ _ _ hK hF h hs hnd U hUW hpos M hM hMi hne c hc
  classical
  obtain ⟨Λ₀, hΛ₀⟩ := hne
  obtain ⟨T₀, hT⟩ : ∃ T₀, Λ₀ ⊓ (orthK h U).restrictScalars (𝓞 K) = T₀ := ⟨_, rfl⟩
  have hT₀ : IsLatIn (orthK h U) T₀ := hT ▸ G9.cut_isLatIn hΛ₀.1 _
  have hT₀i : Formalism.HermitianLatticesTheory.IsIntegralLat h T₀ := hT ▸ G9.integral_of_unimod hΛ₀.2.1 _
  obtain ⟨sY, hsY1, hsY2, hsYfin, hmass⟩ := hG K F V hK hF h hs hnd U hUW hpos T₀ hT₀ hT₀i c hc
  have hrefl : ∀ T, SameGenusFix (F := F) h U T T :=
    fun T _ _ => ⟨1, (isomFix h U).one_mem, autSub_gmap_one _⟩
  have hB : ∀ Λ ∈ GlueSet h U M, IsLatIn (orthK h U) (Λ ⊓ (orthK h U).restrictScalars (𝓞 K)) ∧
      SameGenusFix (F := F) h U T₀ (Λ ⊓ (orthK h U).restrictScalars (𝓞 K)) := by
    intro Λ hΛ
    have hl := G9.cut_isLatIn hΛ.1 (orthK h U)
    refine ⟨hl, ?_⟩
    have e1 := ((h8 K F V hK hF h hs hnd U hUW hpos M hM Λ hΛ _ hl).1).mpr (hrefl _)
    have e2 := ((h8 K F V hK hF h hs hnd U hUW hpos M hM Λ₀ hΛ₀ _ hl).1).mp e1
    rwa [hT] at e2
  have hfib0 : ∀ 𝔭 : Ideal (𝓞 F), 𝔭.IsMaximal → fibP h U 𝔭 M T₀ ≠ 0 :=
    ((h8 K F V hK hF h hs hnd U hUW hpos M hM Λ₀ hΛ₀ T₀ hT₀).1).mpr (by rw [hT]; exact hrefl _)
  have hfibeq : ∀ T, SameGenusFix (F := F) h U T₀ T → ∀ 𝔭 : Ideal (𝓞 F), 𝔭.IsMaximal →
      fibP h U 𝔭 M T = fibP h U 𝔭 M T₀ := by
    intro T hg 𝔭 h𝔭
    obtain ⟨g, hg, e⟩ := hg 𝔭 h𝔭
    have e1 : fibP h U 𝔭 M T = fibP h U 𝔭 M (Formalism.HermitianLatticesTheory.gmap g T₀) := by
      unfold fibP
      rw [← LocalizedFibreSets.gmap_locF, e]
    rw [e1]
    exact (h6 K F V hK hF h hs hnd U hUW M T₀ hM hT₀ 𝔭 h𝔭).2 g hg
  have hdisc : ∀ 𝔭 : Ideal (𝓞 F), 𝔭.IsMaximal → fibP h U 𝔭 M T₀ = discAut h (orthK h U) T₀ 𝔭 :=
    fun 𝔭 h𝔭 => ((h6 K F V hK hF h hs hnd U hUW M T₀ hM hT₀ 𝔭 h𝔭).1 (hfib0 𝔭 h𝔭)).2
  have hfibcard : ∀ T, IsLatIn (orthK h U) T → SameGenusFix (F := F) h U T₀ T →
      Nat.card {Λ : Submodule (𝓞 K) V //
          Λ ∈ GlueSet h U M ∧ Λ ⊓ (orthK h U).restrictScalars (𝓞 K) = T} =
        ∏' 𝔭 : {𝔭 : Ideal (𝓞 F) // 𝔭.IsMaximal}, discAut h (orthK h U) T₀ 𝔭.1 := by
    intro T hTl hg
    rw [(h8 K F V hK hF h hs hnd U hUW hpos M hM Λ₀ hΛ₀ T hTl).2]
    exact tprod_congr fun 𝔭 => by rw [hfibeq T hg 𝔭.1 𝔭.2, hdisc 𝔭.1 𝔭.2]
  have hN : ∏' 𝔭 : {𝔭 : Ideal (𝓞 F) // 𝔭.IsMaximal}, discAut h (orthK h U) T₀ 𝔭.1 ≠ 0 :=
    G9.tprod_nat_ne_zero _ fun 𝔭 => by rw [← hdisc 𝔭.1 𝔭.2]; exact hfib0 𝔭.1 𝔭.2
  let π : Submodule (𝓞 K) V → Submodule (𝓞 K) V := fun Λ => Λ ⊓ (orthK h U).restrictScalars (𝓞 K)
  let B : Set (Submodule (𝓞 K) V) :=
    {T | IsLatIn (orthK h U) T ∧ SameGenusFix (F := F) h U T₀ T}
  have hπ : ∀ (g : isomFix h U) (x : Submodule (𝓞 K) V), π (g • x) = g • π x :=
    fun g x => (G9.gmap_cutW g.2 x).symm
  have hA : ∀ g : isomFix h U, ∀ x ∈ GlueSet h U M, g • x ∈ GlueSet h U M := by
    intro g x hx
    obtain ⟨hx1, hx2, hx3⟩ := hx
    have hact := Formalism.HermitianLatticesTheory.isomAct (𝓞 K) K V h g.1 g.2.1 x
    refine ⟨hact.2.2.2.2.mpr hx1, hact.2.2.2.1.mpr hx2, ?_⟩
    change Formalism.HermitianLatticesTheory.gmap g.1 x ⊓ U.restrictScalars (𝓞 K) = M
    rw [← G9.gmap_cutU g.2, hx3]
    exact G9.gmap_eq_self g.2 fun y hy => by rw [← hM.2]; exact Submodule.subset_span hy
  have hsY1' : ∀ u ∈ sY, u ∈ B := fun u hu => hsY1 u hu
  have hY : ∀ y ∈ B, ∃! t, t ∈ sY ∧ ∃ g : isomFix h U, g • t = y := by
    intro y hy
    obtain ⟨t, ⟨ht, g, hg, e⟩, hu⟩ := hsY2 y hy.1 hy.2
    exact ⟨t, ⟨ht, ⟨g, hg⟩, e⟩, fun t' ⟨ht', ⟨g', hg'⟩, e'⟩ => hu t' ⟨ht', g', hg', e'⟩⟩
  have hfinY : ∀ y ∈ B, ((MulAction.stabilizer (isomFix h U) y : Set (isomFix h U))).Finite :=
    fun y hy => G9.finite_stab (hsYfin y hy.1 hy.2)
  have hfibfin : ∀ u ∈ B, {x | x ∈ GlueSet h U M ∧ π x = u}.Finite := by
    intro u hu
    have hc : Nat.card {x // x ∈ GlueSet h U M ∧ π x = u} ≠ 0 := by
      rw [hfibcard u hu.1 hu.2]
      exact hN
    exact Set.finite_coe_iff.mp (Nat.finite_of_card_ne_zero hc)
  obtain ⟨sX, hsX1, hsX2⟩ := OrbSum.exists_reps_of_cover (G := isomFix h U) (GlueSet h U M) hA
    (⋃ u ∈ (sY : Set (Submodule (𝓞 K) V)), {x | x ∈ GlueSet h U M ∧ π x = u})
    (sY.finite_toSet.biUnion fun u hu => hfibfin u (hsY1' u hu))
    (fun x hx => by
      obtain ⟨u, -, hx'⟩ := Set.mem_iUnion₂.mp hx
      exact hx'.1)
    (by
      intro x hx
      obtain ⟨u, ⟨hu, g, e⟩, -⟩ := hY (π x) (hB x hx)
      refine ⟨g⁻¹ • x, Set.mem_biUnion (Finset.mem_coe.mpr hu) ⟨hA _ x hx, ?_⟩, g,
        smul_inv_smul g x⟩
      rw [hπ, ← e, inv_smul_smul])
  refine ⟨sX, hsX1, ?_, ?_, ?_⟩
  · intro Λ hΛ
    obtain ⟨t, ⟨ht, g, e⟩, hu⟩ := hsX2 Λ hΛ
    exact ⟨t, ⟨ht, g.1, g.2, e⟩, fun t' ⟨ht', g', hg', e'⟩ => hu t' ⟨ht', ⟨g', hg'⟩, e'⟩⟩
  · intro Λ hΛ
    have hb := hB Λ (hsX1 Λ hΛ)
    refine (hsYfin _ hb.1 hb.2).subset ?_
    rintro g ⟨hg, e⟩
    exact ⟨hg, by rw [G9.gmap_cutW hg, e]⟩
  · have e1 : ∀ Λ ∈ sX, ((Nat.card (stabFix h U Λ) : ℕ) : ℝ)⁻¹ =
        ((Nat.card (MulAction.stabilizer (isomFix h U) Λ) : ℕ) : ℝ)⁻¹ :=
      fun Λ _ => by rw [G9.card_stab]
    rw [Finset.sum_congr rfl e1, OrbSum.sum_orbits_on π hπ (GlueSet h U M) B hA
      (fun x hx => hB x hx) sX sY hsX1 hsY1' hsX2 hY hfinY]
    have e2 : ∀ u ∈ sY, (Nat.card {x // x ∈ GlueSet h U M ∧ π x = u} : ℝ) /
        (Nat.card (MulAction.stabilizer (isomFix h U) u) : ℝ) =
        ((∏' 𝔭 : {𝔭 : Ideal (𝓞 F) // 𝔭.IsMaximal}, discAut h (orthK h U) T₀ 𝔭.1 : ℕ) : ℝ) *
          ((Nat.card (stabFix h U u) : ℕ) : ℝ)⁻¹ := by
      intro u hu
      rw [G9.card_stab, div_eq_mul_inv]
      congr 1
      exact_mod_cast hfibcard u (hsY1 u hu).1 (hsY1 u hu).2
    rw [Finset.sum_congr rfl e2, ← Finset.mul_sum, hmass]
    have hJ : ∀ 𝔭 : Ideal (𝓞 F), 𝔭.IsMaximal →
        vJ h (orthK h U) T₀ 𝔭 = vJ h U M 𝔭 ∧ cJ h (orthK h U) T₀ 𝔭 = cJ h U M 𝔭 := by
      intro 𝔭 h𝔭
      obtain ⟨b, a, hJM⟩ := (h1 K F V hK hF h hs).1 U M (G9.nondegOn_U hs hUW) hM hMi 𝔭 h𝔭
      obtain ⟨b', a', hJT⟩ :=
        (h1 K F V hK hF h hs).1 _ T₀ (G9.nondegenerate_on_orth_compl hs hnd hUW) hT₀ hT₀i 𝔭 h𝔭
      have hiso := ((h6 K F V hK hF h hs hnd U hUW M T₀ hM hT₀ 𝔭 h𝔭).1 (hfib0 𝔭 h𝔭)).1
      have E := G9.vJof_eq_of_jordan h2 hK hF hs hM hT₀ h𝔭 hJM hJT hiso
      have EM := G9.vJ_cJ_eq h2 hK hF hs hM h𝔭 hJM
      have ET := G9.vJ_cJ_eq h2 hK hF hs hT₀ h𝔭 hJT
      exact ⟨by rw [EM.1, ET.1, E.1], by rw [EM.2, ET.2, E.2]⟩
    have hnM : nM F h (orthK h U) T₀ = nM F h U M := by
      unfold nM
      exact tprod_congr fun 𝔭 => by rw [(hJ 𝔭.1 𝔭.2).1]
    rw [hnM]
    congr 1
    exact tprod_congr fun 𝔭 => by rw [(hJ 𝔭.1 𝔭.2).2]
end Formalism.L2.SG.Pf.Cnt
