-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.coverAlg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:28:35.12022+00:00
-- url     : https://prove2.me/submissions/8f96ca7a-0426-4517-b1a3-6ae078d75d68

import Definitions.hex_38.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfTrivial
import Definitions.hex_1f.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_QkExtExistsSt
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped Pointwise
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} (l : Level H) (N : Type)
    [AddCommGroup N] [Module (𝓞 E) N] (a : N)
    (ha : ∀ m ∈ l.Mb, m • a ∈ ((l.M : 𝓞 E)) • (⊤ : Submodule (𝓞 E) N)) :
    a ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞 E) N) := by

  have h1 : (1 : 𝓞 E) ∈ l.Mb ⊔ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) := by
    rw [l.coprime]; exact Submodule.mem_top
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp h1

  have hle : l.Mb * l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) ≤ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) :=
    Ideal.mul_le_right (I := l.Mb) (J := l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E))
  rw [l.prod] at hle
  have hM : (l.M : 𝓞 E) ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) :=
    SetLike.le_def.mp hle (Ideal.subset_span (Set.mem_singleton _))
  have hua : u • a ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞 E) N) := by
    obtain ⟨b, -, hb⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp (ha u hu)
    rw [← hb]
    exact Submodule.smul_mem_smul hM Submodule.mem_top
  have hva : v • a ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞 E) N) :=
    Submodule.smul_mem_smul hv Submodule.mem_top
  have key := Submodule.add_mem _ hua hva
  rwa [← add_smul, huv, one_smul] at key
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
