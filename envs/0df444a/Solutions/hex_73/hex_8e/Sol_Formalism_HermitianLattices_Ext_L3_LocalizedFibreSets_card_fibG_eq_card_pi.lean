-- Prove2me | solution 1 for Formalism.HermitianLattices.Ext.L3.LocalizedFibreSets.card_fibG_eq_card_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T08:07:45.943631+00:00
-- url     : https://prove2.me/submissions/719a52ac-0a2a-4902-a39b-a4948abb905e

import Definitions.hex_b5.hex_62.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_InvMemLocROfUnimod
import Definitions.hex_aa.hex_a8.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_AdjoinIntegralOfNonempty
import Theorems.hex_4e.hex_e8.Thm_Formalism_HermitianLattices_Ext_L3_LocalizedFibreSets_locF_mem_fibSet
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_d0.hex_8f.Thm_Formalism_HermitianLattices_Ext_L3_LocF_iInf_locF
import Theorems.hex_83.hex_c3.Thm_Formalism_HermitianLattices_Ext_L3_LocF_patch
import Theorems.hex_f7.hex_62.Thm_Formalism_HermitianLattices_Ext_L3_LocalizedFibreSets_gmap_locF
import Theorems.hex_69.hex_38.Thm_Formalism_HermitianLattices_Ext_L3_locF_eq_loc
import Theorems.hex_c3.hex_c2.Thm_P2M_Formalism_HermitianLattices_Ext_L3_VecSplit_isLattice_adjoin_iff__9a69000cf349
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply


section
open NumberField Module Formalism.HermitianLattices.Ext.L3.SplitA
noncomputable section
namespace Formalism.HermitianLattices.Ext.L3.LocalizedFibreSets
variable {K F V V' : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F]
  [Algebra F K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V] [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
  [Module (𝓞 K) V'] [IsScalarTower (𝓞 K) K V']
variable {h : V →ₗ⋆[K] V →ₗ[K] K} {h' : V' →ₗ⋆[K] V' →ₗ[K] K}
private theorem isLattice_gmap_of_isLattice (g : V ≃ₗ[K] V) {L : Submodule (𝓞 K) V}
    (hL : Submodule.IsLattice K L) : Submodule.IsLattice K (Formalism.HermitianLatticesTheory.gmap g L) := by
  obtain ⟨hfg, hspan⟩ := hL
  refine ⟨hfg.map _, ?_⟩
  show Submodule.span K ((L.map ((g : V →ₗ[K] V).restrictScalars (𝓞 K)) : Set V)) = ⊤
  rw [Submodule.map_coe, LinearMap.coe_restrictScalars, Submodule.span_image, hspan,
    Submodule.map_top, LinearEquiv.range]
private theorem comap_algebraMap_isMaximal_of_isMaximal (P : Ideal (𝓞 K)) (hP : P.IsMaximal) :
    (P.comap (algebraMap (𝓞 F) (𝓞 K))).IsMaximal := by
  haveI := hP
  first
  | exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P
  | exact inferInstance
  | exact Ideal.IsMaximal.under (𝓞 F) P
end Formalism.HermitianLattices.Ext.L3.LocalizedFibreSets
end
end

set_option autoImplicit false
open NumberField Module Formalism.HermitianLattices.Ext.L3.SplitA
noncomputable section
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.L3 Formalism.HermitianLattices.Ext.L3.LocalizedFibreSets
variable {K F V V' : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F]
  [Algebra F K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V] [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
  [Module (𝓞 K) V'] [IsScalarTower (𝓞 K) K V']
variable {h : V →ₗ⋆[K] V →ₗ[K] K} {h' : V' →ₗ⋆[K] V' →ₗ[K] K}
namespace Formalism.HermitianLattices.Ext.L3.LocalizedFibreSets
theorem _root_.solution (hK : Formalism.HermitianLatticesTheory.IsCMUnram K) (hF : IsFixF K F) (S : VecSplit h h')
    {L : Submodule (𝓞 K) V} (hL : Submodule.IsLattice K L) {Λ' : Submodule (𝓞 K) V'}
    (hΛ' : Submodule.IsLattice K Λ') (s : Finset {𝔭 : Ideal (𝓞 F) // 𝔭.IsMaximal})
    (hs1 : ∀ 𝔭 ∉ s, fibSet S L 𝔭.1 Λ' = {locF 𝔭.1 (S.adjoin Λ')}) :
    Nat.card (fibG S L Λ') = Nat.card (∀ 𝔭 : s, fibSet S L 𝔭.1.1 Λ') := by
  classical
  have hN : Submodule.IsLattice K (S.adjoin Λ') := (VecSplit.isLattice_adjoin_iff' (S := S) Λ').2 hΛ'
  have hsing : ∀ 𝔭 ∉ s, locF 𝔭.1 (S.adjoin Λ') ∈ fibSet S L 𝔭.1 Λ' := fun 𝔭 h𝔭 => by
    rw [hs1 𝔭 h𝔭]; rfl
  let Φ : fibG S L Λ' → ∀ 𝔭 : s, fibSet S L 𝔭.1.1 Λ' := fun Λ 𝔭 =>
    ⟨locF 𝔭.1.1 Λ.1, locF_mem_fibSet hK hF S Λ.2 𝔭.1.2⟩
  have hloc : ∀ (Λ : fibG S L Λ') (𝔭 : {𝔭 : Ideal (𝓞 F) // 𝔭.IsMaximal}), 𝔭 ∉ s →
      locF 𝔭.1 Λ.1 = locF 𝔭.1 (S.adjoin Λ') := by
    intro Λ 𝔭 h𝔭
    have := locF_mem_fibSet hK hF S Λ.2 𝔭.2
    rw [hs1 𝔭 h𝔭] at this
    exact this
  have hinj : Function.Injective Φ := by
    intro Λ₁ Λ₂ e
    apply Subtype.ext
    rw [← LocF.iInf_locF (F := F) Λ₁.1, ← LocF.iInf_locF (F := F) Λ₂.1]
    refine iInf_congr fun 𝔭 => ?_
    by_cases h𝔭 : 𝔭 ∈ s
    · exact congrArg (fun φ => (φ ⟨𝔭, h𝔭⟩).1) e
    · rw [hloc Λ₁ 𝔭 h𝔭, hloc Λ₂ 𝔭 h𝔭]
  have hsurj : Function.Surjective Φ := by
    intro f
    have hg : ∀ 𝔭 : s, ∃ g ∈ Formalism.HermitianLatticesTheory.isom h, Formalism.HermitianLatticesTheory.gmap g (locF 𝔭.1.1 L) = (f 𝔭).1 := by
      intro 𝔭
      obtain ⟨-, hex, -, -⟩ := (f 𝔭).2
      exact hex
    choose g hgi hgf using hg
    let B : {𝔭 : Ideal (𝓞 F) // 𝔭.IsMaximal} → Submodule (𝓞 K) V := fun 𝔭 =>
      if h𝔭 : 𝔭 ∈ s then Formalism.HermitianLatticesTheory.gmap (g ⟨𝔭, h𝔭⟩) L else S.adjoin Λ'
    have hBlat : ∀ 𝔭, Submodule.IsLattice K (B 𝔭) := by
      intro 𝔭
      by_cases h𝔭 : 𝔭 ∈ s
      · simp only [B, dif_pos h𝔭]
        exact isLattice_gmap_of_isLattice _ hL
      · simp only [B, dif_neg h𝔭]
        exact hN
    have hBs : ∀ 𝔭 ∉ s, B 𝔭 = S.adjoin Λ' := fun 𝔭 h𝔭 => by simp only [B, dif_neg h𝔭]
    obtain ⟨hMlat, hMloc⟩ := LocF.patch hN s B hBlat hBs
    have hBf : ∀ 𝔭 (h𝔭 : 𝔭 ∈ s), locF 𝔭.1 (B 𝔭) = (f ⟨𝔭, h𝔭⟩).1 := by
      intro 𝔭 h𝔭
      simp only [B, dif_pos h𝔭]
      rw [← gmap_locF]
      exact hgf ⟨𝔭, h𝔭⟩
    have hBmem : ∀ 𝔭, locF 𝔭.1 (B 𝔭) ∈ fibSet S L 𝔭.1 Λ' := by
      intro 𝔭
      by_cases h𝔭 : 𝔭 ∈ s
      · rw [hBf 𝔭 h𝔭]; exact (f ⟨𝔭, h𝔭⟩).2
      · rw [hBs 𝔭 h𝔭]; exact hsing 𝔭 h𝔭
    have hMmem : (⨅ 𝔭 : {𝔭 : Ideal (𝓞 F) // 𝔭.IsMaximal}, locF 𝔭.1 (B 𝔭)) ∈ fibG S L Λ' := by
      refine ⟨⟨hMlat, ?_⟩, ?_, ?_⟩
      · intro P hP
        have h𝔭 : (P.comap (algebraMap (𝓞 F) (𝓞 K))).IsMaximal := comap_algebraMap_isMaximal_of_isMaximal P hP
        obtain ⟨-, ⟨g', hg', e'⟩, -, -⟩ := hBmem ⟨_, h𝔭⟩
        refine ⟨g', hg', ?_⟩
        rw [← locF_eq_loc hK hF hP, ← locF_eq_loc hK hF hP]
        rw [hMloc ⟨_, h𝔭⟩]
        exact e'
      · rw [Submodule.mem_iInf]
        intro 𝔭
        obtain ⟨-, -, hx, -⟩ := hBmem 𝔭
        exact hx
      · show Submodule.comap _ _ = Λ'
        rw [Submodule.comap_iInf]
        conv_rhs => rw [← LocF.iInf_locF (F := F) Λ']
        refine iInf_congr fun 𝔭 => ?_
        obtain ⟨-, -, -, hc⟩ := hBmem 𝔭
        exact hc
    refine ⟨⟨_, hMmem⟩, ?_⟩
    funext 𝔭
    apply Subtype.ext
    show locF 𝔭.1.1 (⨅ 𝔮 : {𝔭 : Ideal (𝓞 F) // 𝔭.IsMaximal}, locF 𝔮.1 (B 𝔮)) = (f 𝔭).1
    rw [hMloc 𝔭.1]
    exact hBf 𝔭.1 𝔭.2
  exact Nat.card_congr (Equiv.ofBijective Φ ⟨hinj, hsurj⟩)
end Formalism.HermitianLattices.Ext.L3.LocalizedFibreSets
