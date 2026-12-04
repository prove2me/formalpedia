-- Prove2me | solution 1 for PositivityTheory.ThK.finInert_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:41:42.471655+00:00
-- url     : https://prove2.me/submissions/80cf6d19-5a15-4826-aee7-aad37068fc26

import Definitions.hex_4f.hex_77.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_CompDef
import Definitions.hex_ff.hex_29.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_ExistsEigenLift
import Theorems.hex_9c.hex_c8.Thm_PositivityTheory_ThK_exists_eigen_lift
import Theorems.hex_84.hex_eb.Thm_PositivityTheory_ThK_IsLocRep_ev_comp
import Theorems.hex_cc.hex_5f.Thm_PositivityTheory_ThK_IsLocRep_exists_char
import Theorems.hex_e6.hex_c9.Thm_PositivityTheory_ThK_finAt_of
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThK
open scoped Matrix
open NumberField IsDedekindDomain Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
namespace PositivityTheory.ThK
theorem _root_.solution (hKS : CompAtTriple) (hR : CoinvEmbeds) (hA : LocRepEx) (hB1 : KCompact)
    (hB2 : Iwasawa) (hC1 : EvLine) (hC2 : EvVac) (hD : VacEigen) (hE : InertOf) : FinInert := by
  classical
  intro F E _ _ _ _ _ σ B a a' G X om om' hT v ⟨hv, he⟩
  obtain ⟨w, hw⟩ := hE F E σ B hT.base v he
  have P : PairOK B G.V G.W G.M om := ⟨hT.base, ⟨_, _, hT.geo.hV⟩, ⟨_, _, hT.geo.hW⟩, hT.geo.hM, _, _, hT.weil⟩
  have P' : PairOK B G.V' G.W G.M' om' := ⟨hT.base, ⟨_, _, hT.geo.hV'⟩, ⟨_, _, hT.geo.hW⟩, hT.geo.hM', _, _, hT.weil'⟩
  obtain ⟨ω, ρ, L⟩ := hA F E σ _ _ B _ _ _ _ P v
  obtain ⟨ω', ρ', L'⟩ := hA F E σ _ _ B _ _ _ _ P' v
  obtain ⟨-, hirr, p, h1, h2, h3⟩ := hKS F E σ B a a' G X om om' hT v w hw hv
  obtain ⟨m, Cy, hL, hAd, hIw, hch⟩ := hB2 F E σ _ _ B _ _ _ _ P v hT.geo.even ⟨w, hw⟩
  obtain ⟨l, hl, hl0⟩ := hC2 F E σ _ _ B _ _ _ _ P v ⟨w, hw⟩ m Cy hL hAd
  obtain ⟨l', hl', hl0'⟩ := hC2 F E σ _ _ B _ _ _ _ P' v ⟨w, hw⟩ m Cy hL hAd
  obtain ⟨hs, hn, -⟩ := hT.geo.hM.vac v
  obtain ⟨hs', hn', -⟩ := hT.geo.hM'.vac v
  obtain ⟨R1, R2⟩ := hR F E σ B a a' G X om om' hT v w hw hv m Cy hL
  have o1 := one_mem_UAt (σ := σ) G.V v
  have o1' := one_mem_UAt (σ := σ) G.V' v
  have oW := one_mem_UAt (σ := σ) G.W v
  have h5 : G.M'.vac v ∉ augAt om' v := fun h => hl0' ((R2 l' hl' ⟨_, hs', hl0'⟩ _ hs').1 h 1 oW _
    ((L'.acts 1 o1' 1 oW _ hs' _).2 (L'.one _ hs').symm))
  have h3' : ∀ h ∈ UAt σ G.W (evFin F v), ∀ φ ∈ SB _, ∀ φ' ∈ SB _, p φ = (augAt om' v).mkQ φ' →
      p (ω (1, h) φ) = (augAt om' v).mkQ (ω' (1, h) φ') := fun h hh φ hφ φ' hφ' =>
    h3 h hh φ hφ φ' hφ' _ (L.pres 1 o1 h hh φ hφ) _ (L'.pres 1 o1' h hh φ' hφ') ((L.acts 1 o1 h hh φ hφ _).2 rfl)
      ((L'.acts 1 o1' h hh φ' hφ' _).2 rfl)
  obtain ⟨c, hc⟩ := L.exists_char hs hn (hD F E σ _ _ B _ _ _ _ P v)
  obtain ⟨c', hc'⟩ := L'.exists_char hs' hn' (hD F E σ _ _ B _ _ _ _ P' v)
  haveI : IsTopologicalRing (AE F E) := IsModuleTopology.isTopologicalRing (AF F) (AE F E)
  haveI : IsTopologicalGroup (GL (Fin (a + a')) (AE F E)) := inferInstance
  haveI : IsTopologicalGroup (UA σ G.W.J) := inferInstance
  haveI : IsTopologicalGroup (KSub σ G.W v) := inferInstance
  haveI : CompactSpace (KSub σ G.W v) := isCompact_iff_compactSpace.1 (hB1 F E σ _ _ B _ _ _ _ P v)
  obtain ⟨f₀, hf₀, hpf₀⟩ : (augAt om' v).mkQ (G.M'.vac v) ∈ (SB _).map p := h1 ▸ Submodule.mem_map_of_mem hs'
  obtain ⟨f, hf, hpf⟩ := exists_eigen_lift L.onK c' (p ∘ₗ (SB _).subtype) ⟨f₀, hf₀⟩ (by
      obtain ⟨U, hU, hU'⟩ := L.smooth f₀ hf₀
      obtain ⟨U₁, hU₁, hU₁'⟩ := L'.smooth _ hs'
      refine ⟨Subtype.val ⁻¹' (U ∩ U₁), continuous_subtype_val.continuousAt (Filter.inter_mem hU hU₁), fun k hk =>
        ⟨Subtype.ext (hU' k.1 hk.1 k.2.1), Units.ext (smul_left_injective ℂ hn' ?_)⟩⟩
      change _ • _ = (1 : ℂ) • _
      rw [← hc' k, one_smul]
      exact hU₁' k.1 hk.2 k.2.1)
    fun k => by
      change p (ω (1, k.1) f₀) = _ • p f₀
      rw [h3' k.1 k.2.1 f₀ hf₀ _ hs' hpf₀, hc' k, map_smul, hpf₀]
  have hf' : ∀ k : KSub σ G.W v, ω (1, k.1) f.1 = (c' k : ℂ) • f.1 := fun k => congrArg Subtype.val (hf k)
  have hpf' : p f.1 = (augAt om' v).mkQ (G.M'.vac v) := hpf.trans hpf₀
  have hγ : ∀ g ∈ PAt σ G.W v Cy, ∃ γ : ℂ, ∀ φ ∈ SB _, l (ω (1, g) φ) = γ * l φ := fun g hg =>
    hC1 F E σ _ _ B _ _ _ _ P v m Cy hL l _ hl (L.ev_comp hL.supp hl hg) ⟨_, hs, hl0⟩
  have key : ∀ z ∈ SB _, (∀ k : KSub σ G.W v, ∃ t : ℂ, ω (1, k.1) z = t • z) → l z = 0 → z ∈ augAt om v := fun z hz hk h0 =>
    (R1 l hl ⟨_, hs, hl0⟩ z hz).2 fun h hh φ₁ ha => by
      obtain ⟨g, hg, k, hkK, rfl⟩ := hIw h hh
      obtain ⟨γ, hγ'⟩ := hγ g hg
      obtain ⟨t, ht⟩ := hk ⟨k, hkK⟩
      rw [(L.acts 1 o1 _ hh z hz _).1 ha, L.mulW hg.1 hkK.1 hz, hγ' _ (L.pres 1 o1 k hkK.1 z hz), ht, map_smul, h0,
        smul_zero, mul_zero]
  have hlf : l f.1 ≠ 0 := fun h0 => h5 ((Submodule.Quotient.mk_eq_zero _).1
    (hpf'.symm.trans (h2 (key f.1 f.2 (fun k => ⟨_, hf' k⟩) h0))))
  have hcc : ∀ k : KSub σ G.W v, c k = c' k := fun k => by
    have := hch (fun g => if hg : g ∈ KSub σ G.W v then ((c ⟨g, hg⟩ / c' ⟨g, hg⟩ : ℂˣ) : ℂ) else 0)
      (fun g hg g' hg' => by
        have hg₁ : g ∈ KSub σ G.W v := hg
        have hg₂ : g' ∈ KSub σ G.W v := hg'
        rw [dif_pos (mul_mem hg₁ hg₂), dif_pos hg₁, dif_pos hg₂, ← Units.val_mul, div_mul_div_comm, ← map_mul, ← map_mul]
        rfl)
      (fun g hg hgP => by
        have hg₁ : g ∈ KSub σ G.W v := hg
        obtain ⟨γ, hγ'⟩ := hγ g hgP
        have a1 := hγ' _ hs
        have a2 := hγ' _ f.2
        rw [hc ⟨g, hg₁⟩, map_smul, smul_eq_mul] at a1
        rw [hf' ⟨g, hg₁⟩, map_smul, smul_eq_mul] at a2
        have : c ⟨g, hg₁⟩ = c' ⟨g, hg₁⟩ :=
          Units.ext ((mul_right_cancel₀ hl0 a1).trans (mul_right_cancel₀ hlf a2).symm)
        rw [dif_pos hg₁, this, div_self', Units.val_one]) k.1 k.2
    rw [dif_pos k.2] at this
    exact div_eq_one.1 (Units.ext this)
  set t := l f.1 / l (G.M.vac v) with ht
  have ht0 : t ≠ 0 := div_ne_zero hlf hl0
  have hz := h2 (key (f.1 - t • G.M.vac v) (sub_mem f.2 (Submodule.smul_mem _ _ hs))
    (fun k => ⟨c k, by rw [map_sub, map_smul, hf' k, hc k, ← hcc k, smul_sub, smul_comm]⟩)
    (by rw [map_sub, map_smul, smul_eq_mul, ht, div_mul_cancel₀ _ hl0, sub_self]))
  rw [LinearMap.mem_ker, map_sub, map_smul, hpf', sub_eq_zero] at hz
  refine finAt_of L L' hv hs hs' hirr (t • p) ((Submodule.map_smul _ _ _ ht0).trans h1)
    (fun φ hφ => by rw [LinearMap.mem_ker, LinearMap.smul_apply, h2 hφ, smul_zero]) (fun h hh φ hφ φ' hφ' e => ?_) hz.symm h5
  rw [LinearMap.smul_apply, ← map_smul] at e ⊢
  rw [← map_smul]
  exact h3' h hh _ (Submodule.smul_mem _ _ hφ) _ hφ' e
end PositivityTheory.ThK
