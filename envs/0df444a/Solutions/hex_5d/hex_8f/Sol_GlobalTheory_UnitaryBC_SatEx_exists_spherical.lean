-- Prove2me | solution 1 for GlobalTheory.UnitaryBC.SatEx.exists_spherical
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:31:43.70183+00:00
-- url     : https://prove2.me/submissions/7d92d05a-c48b-42ce-8e9e-48a6233154f5

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_b1.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSatAtConstOne
import Definitions.hex_36.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivLocProdTriv
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_8d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSatakeParameterSphericalUnramifiedUnitary
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_ac.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSatakeParameterDefiniteUnitaryInertPlace
import Theorems.hex_41.hex_0d.Thm_GlobalTheory_UnitaryBC_SatEx_pull_eq_bot
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_dc.hex_41.Thm_GlobalTheory_CuspRep_LocEx_exists_irred
import Theorems.hex_19.hex_fe.Thm_GlobalTheory_CuspRep_LocEx_mem_fix


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.CuspRep.LocEx Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open GlobalTheory GlobalTheory.UnitaryBC GlobalTheory.UnitaryBC.SatEx
variable {G H : Type} [Group G] [Group H]
variable [TopologicalSpace H] {π : Submodule ℂ (G → ℂ)} {hst : ∀ x, ∀ φ ∈ π, rightReg ℂ G ℂ x φ ∈ π}
  {j : H →* G} {p : G →* H} {Z : Subgroup G}
namespace GlobalTheory.UnitaryBC.SatEx
theorem _root_.solution [IsTopologicalGroup H]
    (hirr : ∀ W ≤ π, (∀ x, ∀ φ ∈ W, rightReg ℂ G ℂ x φ ∈ W) → W = ⊥ ∨ W = π)
    (hdec : ∀ x, (j (p x))⁻¹ * x ∈ Z) (hZ : ∀ x ∈ Z, ∀ h, x * j h = j h * x) (hsm : IsSmooth (pull π hst j))
    {K : Subgroup H} (hKo : IsOpen (K : Set H)) (hK : IsCompact (K : Set H)) {φ : π} (h0 : φ ≠ 0)
    (hφ : φ ∈ fixed (pull π hst j) K) (U : Submodule ℂ π) (hU : ∀ g, ∀ v ∈ U, pull π hst j g v ∈ U) (hφU : φ ∈ U)
    (hfin : ∀ K' : Subgroup H, IsOpen (K' : Set H) → FiniteDimensional ℂ ↥(U ⊓ fixed (pull π hst j) K')) :
    ∃ σ : SmIrr H, IsAdmissible σ.ρ ∧ GlobalTheory.LGrp.IsSpherical σ.ρ K ∧
      ∃ f : σ.V →ₗ[ℂ] π, f ≠ 0 ∧ ∀ g v, f (σ.ρ g v) = pull π hst j g (f v) := by
  have h2 := pull_eq_bot (hst := hst) hirr hdec hZ hsm hK h0 hφ
  obtain ⟨σ, ⟨f, hf0, hf⟩, ha⟩ := exists_irred hsm hKo h2 U hU ((Submodule.ne_bot_iff _).2 ⟨φ, hφU, h0⟩) hfin
  refine ⟨σ, ha, ?_, f, hf0, hf⟩
  have hker : LinearMap.ker f = ⊥ := by
    rcases ((CuspRep.isIrreducible_iff _).1 σ.irred).2 (LinearMap.ker f) (fun g v hv => by
      rw [LinearMap.mem_ker, hf, LinearMap.mem_ker.1 hv, map_zero]) with h | h
    · exact h
    · exact absurd (LinearMap.ker_eq_top.1 h) hf0
  have hr : LinearMap.range f ≠ ⊥ := by rwa [Ne, LinearMap.range_eq_bot]
  have hW : LinearMap.range f ⊓ fixed (pull π hst j) K ≠ ⊥ := fun e => hr (h2 _ (by
    rintro g _ ⟨v, rfl⟩
    exact ⟨_, hf g v⟩) e)
  obtain ⟨x, ⟨⟨u, rfl⟩, hx⟩, hx0⟩ := (Submodule.ne_bot_iff _).1 hW
  refine (Submodule.ne_bot_iff _).2 ⟨u, mem_fix.2 fun k hk => LinearMap.ker_eq_bot.1 hker ?_,
    fun e => hx0 (by rw [e, map_zero])⟩
  rw [hf]
  exact mem_fix.1 hx k hk
end GlobalTheory.UnitaryBC.SatEx
