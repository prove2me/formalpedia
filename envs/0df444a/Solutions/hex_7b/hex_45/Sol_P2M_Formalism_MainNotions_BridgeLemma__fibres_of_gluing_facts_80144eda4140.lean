-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__fibres_of_gluing_facts_80144eda4140
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:38:16.022404+00:00
-- url     : https://prove2.me/submissions/3756e2f6-294d-4c16-ae6d-910c0b7ccf06

import Definitions.hex_84.hex_e2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_CardOrbitMulCardStabilizer
import Definitions.hex_7b.hex_a6.Def_Formalism_ThetaLiftIndependence_ThetaOrbitSums_LatLiftIndep
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_16.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GluingMassOfGluingFacts
import Theorems.hex_03.hex_5e.Thm_P2M_Formalism_MainNotions_BridgeLemma__partInW_gmap_extendByOne_dbf7b9e62391
import Theorems.hex_b0.hex_3e.Thm_P2M_Formalism_MainNotions_BridgeLemma__partInW_latticeWithZ_aa5b83b91577
import Theorems.hex_4a.hex_43.Thm_P2M_Formalism_MainNotions_BridgeLemma__one_mem_flag_stabilizer_de6858d1e3b2
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_6c.hex_65.Thm_Formalism_HermitianLatticesTheory_final_autFinite
import Theorems.hex_e0.hex_4b.Thm_P2M_Formalism_MainNotions_BridgeLemma__sum_fibre_inv_card_stabilizer_a3aee00d35a9
import Theorems.hex_40.hex_43.Thm_P2M_Formalism_MainNotions_BridgeLemma__trace_inner_self_pos_7011c6d5dc04


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticesTheory Formalism.ThetaLiftIndependence.LatticeLiftIndependence
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Classical
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (D : D7) (u : D.what₂.Word) (hpos : IsPosDef (D.sp.X 0).hT)
    (h1 : LatticeClassesIff D u) (h2 : CardAutEqCardIsometryStabilizer D u) (h3 : IsometriesTransportLattices D u) (h4 : GluingCount D u)
    (h5 : OrthLatticesOneGenus D u) : FibresOrthLatticeOneGenus D u := by
  intro hT hT3 hsp F0 he hz Λ hΛ s hs
  refine ⟨fun Λ' hΛ' => h5 hT hT3 hsp F0 he hz Λ hΛ Λ' (hs.1 Λ' hΛ'), fun M hM => ?_⟩
  have g1 := h1 hT hT3 hsp F0 he hz
  have g2 := h2 hT hT3 hsp F0 he hz
  have g3 := h3 hT hT3 hsp F0 he hz
  obtain ⟨g4f, g4c⟩ := h4 hT hT3 hsp F0 he hz Λ hΛ M hM
  letI := unitaryActOnLatticesWLine D
  letI := unitaryActOnLatticesW D
  have hinj : Set.InjOn (latticeWithZ D F0) (s : Set (LatV D)) := by
    intro Λ₁ hΛ₁ Λ₂ hΛ₂ heq
    rw [Finset.mem_coe] at hΛ₁ hΛ₂
    obtain ⟨σ, hσ, hσe⟩ := (g1 Λ₁ Λ₂ (hs.1 _ hΛ₁) (hs.1 _ hΛ₂)).2
      ⟨1, (isom (D.sp.X 0).hT).one_mem, by rw [extendByOne_one, gmap_one, heq]⟩
    obtain ⟨Λ₀, _, huniq⟩ := hs.2 Λ₂ (hs.1 _ hΛ₂)
    exact (huniq Λ₁ ⟨hΛ₁, σ, hσ, hσe⟩).trans (huniq Λ₂ ⟨hΛ₂, 1, one_mem_flag_stabilizer D F0, gmap_one _⟩).symm
  have hAfin : Finite (MulAction.stabilizer (isom (D.sp.X 0).hT) M) := by
    have hf := final_autFinite D.host.E (D.sp.X 0).V (D.sp.X 0).hT (D.sp.X 0).herm (trace_inner_self_pos _ hpos) M hM.1
    have := hf.to_subtype
    exact Finite.of_injective
      (fun γ : MulAction.stabilizer (isom (D.sp.X 0).hT) M =>
        (⟨γ.1.1, γ.1.2, γ.2⟩ : {g : (D.sp.X 0).V ≃ₗ[D.host.E] (D.sp.X 0).V | g ∈ isom (D.sp.X 0).hT ∧ gmap g M = M}))
      (fun a b hab => Subtype.ext (Subtype.ext (congrArg (fun x => x.1) hab)))
  have key := sum_fibre_inv_card_stabilizer (Γ := isom (D.sp.X 0).hT) (intersectFirstSummand D) (fun γ x => partInW_gmap_extendByOne D γ.1 x)
    {𝓛 | ∃ Λ', IsRowLat D F0 Λ' ∧ latticeWithZ D F0 Λ' = 𝓛}
    (by
      rintro γ _ ⟨Λ₁, hΛ₁, rfl⟩
      obtain ⟨Λ₂, hΛ₂, e⟩ := g3 γ.1 γ.2 Λ₁ hΛ₁
      exact ⟨Λ₂, hΛ₂, e⟩)
    (s.image (latticeWithZ D F0))
    (by
      intro x hx
      obtain ⟨Λ₁, hΛ₁, rfl⟩ := Finset.mem_image.1 hx
      exact ⟨Λ₁, hs.1 _ hΛ₁, rfl⟩)
    (by
      rintro _ ⟨Λ₂, hΛ₂, rfl⟩
      obtain ⟨Λ₀, ⟨hΛ₀, σ, hσ, hσe⟩, huniq⟩ := hs.2 Λ₂ hΛ₂
      obtain ⟨γ, hγ, hγe⟩ := (g1 Λ₀ Λ₂ (hs.1 _ hΛ₀) hΛ₂).1 ⟨σ, hσ, hσe⟩
      refine ⟨latticeWithZ D F0 Λ₀, ⟨Finset.mem_image_of_mem _ hΛ₀, ⟨γ, hγ⟩, hγe⟩, ?_⟩
      rintro y ⟨hy, γ', hγ'⟩
      obtain ⟨Λ₁, hΛ₁, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨σ', hσ', hσe'⟩ := (g1 Λ₁ Λ₂ (hs.1 _ hΛ₁) hΛ₂).2 ⟨γ'.1, γ'.2, hγ'⟩
      rw [huniq Λ₁ ⟨hΛ₁, σ', hσ', hσe'⟩])
    M hAfin g4f
  rw [Finset.filter_image, Finset.sum_image (fun a ha b hb => hinj (Finset.mem_filter.1 ha).1 (Finset.mem_filter.1 hb).1)] at key
  have hcardM : Nat.card (MulAction.stabilizer (isom (D.sp.X 0).hT) M) = Nat.card (Formalism.ThetaLiftIndependence.autL (D.sp.X 0).hT M) :=
    Nat.card_congr
      { toFun := fun γ => ⟨γ.1.1, γ.1.2, γ.2⟩
        invFun := fun g => ⟨⟨g.1, g.2.1⟩, g.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hT1 : 1 ≤ Tu D u := by omega
  rw [g4c, hcardM] at key
  have hfilt : s.filter (fun Λ' => ∃ g ∈ isom (D.sp.X 0).hT, gmap g M = L0X D Λ' (lf D F0)) =
      s.filter (fun Λ' => ∃ γ : isom (D.sp.X 0).hT, γ • M = intersectFirstSummand D (latticeWithZ D F0 Λ')) := by
    refine Finset.filter_congr fun Λ' _ => ?_
    rw [partInW_latticeWithZ D u F0 hz]
    constructor
    · rintro ⟨g, hg, e⟩
      exact ⟨⟨g, hg⟩, e⟩
    · rintro ⟨g, e⟩
      exact ⟨g.1, g.2, e⟩
  rw [hfilt]
  calc _ = ∑ Λ' ∈ s.filter (fun Λ' => ∃ γ : isom (D.sp.X 0).hT, γ • M = intersectFirstSummand D (latticeWithZ D F0 Λ')),
        ((Nat.card (MulAction.stabilizer (isom (D.sp.X 0).hT) (latticeWithZ D F0 Λ')) : ℕ) : ℝ)⁻¹ := by
        refine Finset.sum_congr rfl fun Λ' hΛ' => ?_
        unfold wRow
        rw [g2 Λ' (hs.1 _ (Finset.mem_filter.1 hΛ').1)]
        rfl
    _ = _ := by
        rw [key, div_eq_mul_inv]
        push_cast [Nat.cast_sub hT1]
        rfl
end Formalism.MainNotions.BridgeLemma₂
