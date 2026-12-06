-- Prove2me | solution 1 for GlobalTheory.HeckeModel.exists_heckeOps
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:47:24.53636+00:00
-- url     : https://prove2.me/submissions/42d6db09-8d9a-4d86-9936-33a9b1ef2bf1

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_d4.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RePosOfIsMultIP
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_3c.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMultMapRightTranslateFiniteAdelicNormalizerStatement
import Definitions.hex_38.hex_98.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsDCOfMemDoubleCoset
import Definitions.hex_f0.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotentsStatement
import Definitions.hex_0e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAntiStatement
import Definitions.hex_ce.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlacesStatement
import Definitions.hex_95.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAntiInvolutionOfCharsStatement
import Definitions.hex_c9.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryUnimodularExistsFundamentalDomainStatement
import Definitions.hex_cb.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleCosetSumFundamentalDomainStatement
import Definitions.hex_bd.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicativeInnerProductModelStatement
import Definitions.hex_76.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeOnMemGoodPart
import Theorems.hex_eb.hex_88.Thm_Formalism_IndefR_Mult_goodPart_le
import Theorems.hex_5f.hex_dc.Thm_Formalism_IndefR_Mult_heckeLin_apply
import Theorems.hex_78.hex_0d.Thm_GlobalTheory_HeckeModel_adjoint_eq_of_isDC
import Theorems.hex_4d.hex_92.Thm_GlobalTheory_HeckeModel_comm_card_of_place
import Theorems.hex_25.hex_f5.Thm_GlobalTheory_HeckeModel_exists_lift
import Theorems.hex_b7.hex_77.Thm_GlobalTheory_HeckeModel_heckeOn_mem_goodPart
import Theorems.hex_26.hex_1b.Thm_GlobalTheory_HeckeModel_inv_of_mem_mult
import Theorems.hex_ec.hex_3f.Thm_GlobalTheory_HeckeModel_isDC_of_isCosetRep
import Theorems.hex_d8.hex_28.Thm_GlobalTheory_HeckeModel_mem_of_isDC
import Theorems.hex_56.hex_49.Thm_GlobalTheory_HeckeModel_offAt_of_place
import Theorems.hex_b3.hex_c3.Thm_GlobalTheory_HeckeModel_sum_eq_of_isDC
import Theorems.hex_d0.hex_b9.Thm_GlobalTheory_MultMem_mem_mult_iff
import Theorems.hex_63.hex_cf.Thm_GlobalTheory_T_involution_spherical_hecke_anti
import Theorems.hex_29.hex_22.Thm_GlobalTheory_T_level_hyperspecial_trivialCharacter_splits_off_places
import Theorems.hex_5f.hex_71.Thm_GlobalTheory_T_supported_subgroup_split_commute_primeIdempotents
import Theorems.hex_aa.hex_97.Thm_P2M_GlobalTheory_HeckeModel_Splits_le__e469c89ffae2
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Links Formalism.IndefR.Bridge Formalism.IndefR.Datum
open scoped InnerProductSpace
namespace GlobalTheory.HeckeModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Group
variable {G : Type} [Group G]
theorem Splits.isDC {J K L : Subgroup G} (hs : Splits J K L) {x : G} (hx : x ∈ L) {A : Finset G} (hA : IsDC K x A) :
    IsDC J x A := by
  have hAL := mem_of_isDC hs.le hx hA
  refine ⟨fun a ha => ?_, ?_⟩
  · obtain ⟨k₁, k₂, rfl⟩ := hA.1 a ha
    exact ⟨⟨k₁, hs.le' k₁.2⟩, ⟨k₂, hs.le' k₂.2⟩, rfl⟩
  · rintro g ⟨k₁, k₂, rfl⟩
    obtain ⟨a₁, ha₁, b₁, hb₁, e₁, c₁⟩ := hs.dec k₁ k₁.2
    obtain ⟨a, ⟨ha, hak⟩, -⟩ := hA.2 (a₁ * x) ⟨⟨a₁, ha₁⟩, 1, by simp⟩
    have hmem : a⁻¹ * (k₁ * x * k₂) ∈ J := by
      have : a⁻¹ * ((k₁ : G) * x * k₂) = a⁻¹ * (a₁ * x) * (b₁ * k₂) := by
        rw [e₁, mul_assoc a₁ b₁ x, (c₁ x hx).eq]; group
      rw [this]
      exact J.mul_mem (hs.le' hak) (J.mul_mem hb₁ k₂.2)
    refine ⟨a, ⟨ha, hmem⟩, ?_⟩
    rintro a' ⟨ha', hmem'⟩
    have h1 : a⁻¹ * a' ∈ J := by
      have : a⁻¹ * a' = (a⁻¹ * ((k₁ : G) * x * k₂)) * (a'⁻¹ * (k₁ * x * k₂))⁻¹ := by group
      rw [this]; exact J.mul_mem hmem (J.inv_mem hmem')
    have h2 : a⁻¹ * a' ∈ K := (hs.mem _ (L.mul_mem (L.inv_mem (hAL a ha)) (hAL a' ha'))).1 h1
    exact (hA.2 a' (hA.1 a' ha')).unique ⟨ha', by simp [K.one_mem]⟩ ⟨ha, h2⟩
end Group
end GlobalTheory.HeckeModel
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Links Formalism.IndefR.Bridge Formalism.IndefR.Datum
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.HeckeModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
theorem solution {θ : InfFam D} {M : DSModel V S} {β : GL (Fin V.rank) (Lev.EAf D)}
    {Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)} {N : ℕ} (hβ : IsBaseFrame V β Λ N)
    {L : Formalism.L2.DIV.LevDat D.host.E ℂ V.rank} (hχ : ∀ k ∈ levG V β L, levChi V β L k = 1)
    {G : Type} [Group G] [Fintype G] (eG : G ≃* Formalism.L2.DIV.G0 L.Pg L.r) (c : G → ℂ)
    {μ : Measure (GA D V)} {𝓕 : Set (GA D V)} (hμ : μ.IsHaarMeasure) (hF : IsFundamentalDomain (GQ V) 𝓕 μ)
    {HM : HMod (MMap M)} (hM : HM.Is (goodPart θ M (levS V β L) (levChi V β L) (gaL V β L eG c)) (ipM M μ 𝓕))
    {I : Type} (pl : I → HeightOneSpectrum (𝓞 D.host.E)) (hs : ∀ i, ∃ e, IsIdemAt e (pl i))
    (hN : ∀ i, ((N : ℕ) : 𝓞 D.host.E) ∉ (pl i).asIdeal)
    (hoff : ∀ i PP, PP ∈ L.Pg ∨ PP ∈ L.Q → PP ≠ pl i ∧ ¬ IsConjPl PP (pl i)) :
    ∃ φ : I × ℕ → Module.End ℂ HM.H, (∀ a b, Commute (φ a) (φ b)) ∧ (∀ a, Commute (φ a) (LinearMap.adjoint (φ a))) ∧
      (∀ (P : Formalism.L2.DIV.LevelP L.Pg L.r ℂ) a,
        ((goodPart θ M (levS V β (withP L P)) (levChi V β (withP L P)) (gaL V β L eG c)).comap HM.e).map (φ a) ≤
          (goodPart θ M (levS V β (withP L P)) (levChi V β (withP L P)) (gaL V β L eG c)).comap HM.e) ∧
      ∀ i k, k ≤ V.rank → (∃ α A, IsHeckeAt V (pl i) k α ∧ IsDC (levG V β L) α⁻¹ A) ∧
        ∀ α A, IsHeckeAt V (pl i) k α → IsDC (levG V β L) α⁻¹ A → ∀ z, HM.e (φ (i, k) z) = heckeOn M A (HM.e z) := by
  choose e he using hs
  have hp : ∀ i, IsPrimeIdem (pl i) (e i) (e i + cA D (e i)) := fun i => Or.inl ⟨he i, rfl⟩
  have hq := fun i => (GlobalTheory.T.supported_subgroup_split_commute_primeIdempotents V).2.2.1 (pl i) (e i) _ (hp i)
  have hLg : ∀ i, ∃ large₂ : Subgroup (GA D V), ∀ g, g ∈ large₂ ↔ SuppAt (e i) V g :=
    fun i => ((GlobalTheory.T.supported_subgroup_split_commute_primeIdempotents V).1 _ (hq i).1 (hq i).2.1).1
  choose large₂ hLg using hLg
  have hfin : ∀ i, large₂ i ≤ GfC V := fun i g hg => (hq i).2.2.1 g ((hLg i g).1 hg)
  let K : I → Subgroup (GA D V) := fun i => levG V β L ⊓ large₂ i
  have hK : ∀ i g, g ∈ K i ↔ g ∈ locPart V (KsphC V ∅) (e i) := by
    intro i g
    have h1 := ((GlobalTheory.T.level_hyperspecial_trivialCharacter_splits_off_places V β Λ N L hβ).2 (pl i) (e i) _ (hp i) (hN i) (hoff i)).1 g
    exact ⟨fun h => ⟨(h1 ((hLg i g).1 h.2)).1 h.1, (hLg i g).1 h.2⟩, fun h => ⟨(h1 h.2).2 h.1, (hLg i g).2 h.2⟩⟩
  have hoL : ∀ i, OffAt β L (K i) (large₂ i) := fun i => offAt_of_place hβ (he i) (hN i) (hoff i) (hLg i) (hK i)
  have hoP : ∀ i P, OffAt β (withP L P) (K i) (large₂ i) :=
    fun i P => offAt_of_place (L := withP L P) hβ (he i) (hN i) (hoff i) (hLg i) (hK i)
  have hrep : ∀ i, ∀ x ∈ large₂ i, ∃ A, IsDC (K i) x A := by
    intro i x hx
    obtain ⟨A, -, hA⟩ := (GlobalTheory.T.involution_spherical_hecke_anti V (pl i) (e i) (he i)).2.1 x ((hLg i x).1 hx)
    exact ⟨A, isDC_of_isCosetRep (hK i) hA⟩
  have hα : ∀ a : I × ℕ, ∃ α ∈ large₂ a.1, a.2 ≤ V.rank → ∃ ϖ : 𝓞 D.host.E, ϖ ∈ (pl a.1).asIdeal ∧ ϖ ∉ (pl a.1).asIdeal ^ 2 ∧
      IsHeckeElt V (e a.1) (ϖ : D.host.E) a.2 α := by
    rintro ⟨i, k⟩
    by_cases hk : k ≤ V.rank
    · obtain ⟨ϖ, h1, h2⟩ := Ideal.exists_mem_pow_notMem_pow_succ (pl i).asIdeal (pl i).ne_bot (pl i).isPrime.ne_top 1
      rw [pow_one] at h1
      obtain ⟨α, hα⟩ := ((GlobalTheory.T.involution_spherical_hecke_anti V (pl i) (e i) (he i)).2.2 ϖ h1 h2).1 k hk
      exact ⟨α, (hLg i α).2 hα.2.1, fun _ => ⟨ϖ, h1, h2, hα⟩⟩
    · exact ⟨1, (large₂ i).one_mem, fun h => absurd h hk⟩
  choose α hαL hα using hα
  choose A hA using fun a : I × ℕ => hrep a.1 (α a)⁻¹ ((large₂ a.1).inv_mem (hαL a))
  choose A' hA' using fun a : I × ℕ => hrep a.1 (α a)⁻¹⁻¹ ((large₂ a.1).inv_mem ((large₂ a.1).inv_mem (hαL a)))
  have hmem : ∀ z, HM.e z ∈ goodPart θ M (levS V β L) (levChi V β L) (gaL V β L eG c) :=
    fun z => hM.2.1 ▸ LinearMap.mem_range_self _ z
  have hinv : ∀ i, ∀ T ∈ goodPart θ M (levS V β L) (levChi V β L) (gaL V β L eG c), ∀ v, ∀ k ∈ K i, ∀ h,
      T v (h * k) = T v h := fun i T hT v => inv_of_mem_mult (hoL i) (goodPart_le _ _ _ _ _ hT) v
  have hlift : ∀ i, ∀ x ∈ large₂ i, ∀ B, IsDC (K i) x B → ∃ φ : Module.End ℂ HM.H, ∀ z, HM.e (φ z) = heckeOn M B (HM.e z) :=
    fun i x hx B hB => exists_lift HM hM.1 _ fun z => by
      rw [hM.2.1]
      exact heckeOn_mem_goodPart (hoP i _) (hoL i) (hfin i) eG c hx hB (hmem z)
  choose φ hφ using fun a : I × ℕ => hlift a.1 _ ((large₂ a.1).inv_mem (hαL a)) _ (hA a)
  choose φ' hφ' using fun a : I × ℕ => hlift a.1 _ ((large₂ a.1).inv_mem ((large₂ a.1).inv_mem (hαL a))) _ (hA' a)
  have hcomm : ∀ (ψ ψ' : Module.End ℂ HM.H) (B B' : Finset (GA D V)), (∀ z, HM.e (ψ z) = heckeOn M B (HM.e z)) →
      (∀ z, HM.e (ψ' z) = heckeOn M B' (HM.e z)) →
      (∀ z v, heckeLin V B (heckeLin V B' (HM.e z v)) = heckeLin V B' (heckeLin V B (HM.e z v))) → Commute ψ ψ' := by
    intro ψ ψ' B B' h h' hc
    ext z
    apply hM.1
    rw [Module.End.mul_apply, Module.End.mul_apply, h, h', h', h]
    ext v : 1
    exact hc z v
  refine ⟨φ, fun a b => hcomm _ _ _ _ (hφ a) (hφ b) fun z v => ?_, fun a => ?_, fun P a => ?_, fun i k hk => ⟨?_, ?_⟩⟩
  · rcases (hq a.1).2.2.2.2 (pl b.1) (e b.1) _ (hp b.1) with h0 | ⟨h1, -⟩
    · have hc := ((GlobalTheory.T.supported_subgroup_split_commute_primeIdempotents V).1 _ (hq a.1).1 (hq a.1).2.1).2.2 (e b.1 + cA D (e b.1))
      funext h
      simp only [heckeLin_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y hy => Finset.sum_congr rfl fun x hx => ?_
      have := hc x y h0 ((hLg _ x).1 (mem_of_isDC (hoL a.1).splits.le ((large₂ a.1).inv_mem (hαL a)) (hA a) x hx))
        ((hLg _ y).1 (mem_of_isDC (hoL b.1).splits.le ((large₂ b.1).inv_mem (hαL b)) (hA b) y hy))
      rw [mul_assoc, this.eq, mul_assoc]
    · have hLL : large₂ b.1 = large₂ a.1 := by
        ext g
        rw [hLg, hLg, SuppAt, SuppAt, h1]
      have hKK : K b.1 = K a.1 := by simp only [K, hLL]
      exact (comm_card_of_place (he a.1) (hLg a.1) (hK a.1) ((large₂ a.1).inv_mem (hαL a)) ((large₂ a.1).inv_mem (hLL ▸ hαL b))
        (hA a) (hKK ▸ hA b) (hA' a) (hinv a.1 _ (hmem z) v)).1
  · have hc := (comm_card_of_place (F := 0) (he a.1) (hLg a.1) (hK a.1) ((large₂ a.1).inv_mem (hαL a)) ((large₂ a.1).inv_mem (hαL a))
        (hA a) (hA a) (hA' a) (fun _ _ _ => rfl)).2
    rw [adjoint_eq_of_isDC hμ hF hM (goodPart_le _ _ _ _ _) (hinv a.1) (hA a) (hA' a) hc (hφ a) (hφ' a)]
    exact hcomm _ _ _ _ (hφ a) (hφ' a) fun z v => (comm_card_of_place (he a.1) (hLg a.1) (hK a.1) ((large₂ a.1).inv_mem (hαL a))
      ((large₂ a.1).inv_mem ((large₂ a.1).inv_mem (hαL a))) (hA a) (hA' a) (hA' a) (hinv a.1 _ (hmem z) v)).1
  · rintro _ ⟨z, hz, rfl⟩
    rw [Submodule.mem_comap, hφ]
    exact heckeOn_mem_goodPart (hoP a.1 _) (hoP a.1 P) (hfin a.1) eG c ((large₂ a.1).inv_mem (hαL a)) (hA a) hz
  · obtain ⟨ϖ, h1, h2, h3⟩ := hα (i, k) hk
    exact ⟨α (i, k), A (i, k), ⟨e i, ϖ, he i, h1, h2, h3⟩, (hoL i).splits.isDC ((large₂ i).inv_mem (hαL (i, k))) (hA (i, k))⟩
  · rintro α' B ⟨e', ϖ', he', h1', h2', h3'⟩ hB z
    obtain ⟨ϖ, h1, h2, h3⟩ := hα (i, k) hk
    obtain ⟨rfl, -⟩ := (hq i).2.2.2.1 e' _ (Or.inl ⟨he', rfl⟩)
    obtain ⟨a, ha, b, hb, rfl⟩ := (((GlobalTheory.T.involution_spherical_hecke_anti V (pl i) (e i) (he i)).2.2 ϖ h1 h2).2 k _ h3).2 ϖ' α' h1' h2' h3'
    rw [hφ]
    ext v h
    refine sum_eq_of_isDC ((hoL i).splits.isDC ((large₂ i).inv_mem (hαL (i, k))) (hA (i, k))) hB
      ⟨⟨b, ((hK i b).2 hb).1⟩⁻¹, ⟨a, ((hK i a).2 ha).1⟩⁻¹, by simp [mul_assoc]⟩ (fun k hk h => ?_) h
    rw [((GlobalTheory.MultMem.mem_mult_iff D θ V S M _ _ _).1 (goodPart_le _ _ _ _ _ (hmem z))).lev v k hk h, hχ k hk, one_mul]
