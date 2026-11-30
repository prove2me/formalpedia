-- Prove2me | solution 1 for UpperTheory.smoothDual_exact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:07:58.055938+00:00
-- url     : https://prove2.me/submissions/1417bc4d-d1cf-4f9d-a483-6c045bb20fda

import Definitions.hex_7e.hex_df.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_StrSMul
import Definitions.hex_f4.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_Imports
import Definitions.hex_ae.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_IrrOfConn
import Definitions.hex_56.hex_02.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_SmoothDualExact
import Theorems.hex_47.hex_d4.Thm_UpperTheory_V_Fr_Space_At_comp
import Theorems.hex_a5.hex_c6.Thm_UpperTheory_V_Fr_types


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr
namespace UpperTheory
theorem _root_.solution :
    ∀ {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsCoef l O] {F : Frame l (ResidueField O)} {C₀ : ℕ} {n : ℕ}, F.Ok C₀ → (n = 2 ∨ n = 3) → ∀ (S : Space O F n), ∀ p ∈ S.BB, ∃ (K : Type) (_ : Field K) (_ : Algebra (ResidueField O) K) (ξ : S.A →+* K), RingHom.ker ξ = p.asIdeal ∧ S.FPt ξ ∧ S.u.triM ≤ RingHom.ker ξ := by
  intro l _ O _ _ _ _ F C₀ n hF hn S p hp
  obtain ⟨h1, h2⟩ := hp
  let ξ : S.A →+* p.asIdeal.ResidueField := algebraMap S.A p.asIdeal.ResidueField
  have hk : RingHom.ker ξ = p.asIdeal := Ideal.ker_algebraMap_residueField _
  have hz : ∀ c ∈ maximalIdeal O, ξ.comp (algebraMap O S.A) c = 0 := by
    intro c hc
    have hm : algebraMap O S.B c ∈ S.mB := by
      show algebraMap O S.R c ∈ maximalIdeal S.R
      exact map_nonunit (algebraMap O S.R) c hc
    have : algebraMap O S.A c ∈ p.asIdeal := h1 hm
    rw [← hk] at this
    exact this
  let φ : ResidueField O →+* p.asIdeal.ResidueField :=
    Ideal.Quotient.lift (maximalIdeal O) (ξ.comp (algebraMap O S.A)) hz
  refine ⟨p.asIdeal.ResidueField, inferInstance, φ.toAlgebra, ξ, hk, ?_, ?_⟩
  · letI := φ.toAlgebra
    refine ⟨?_, fun c => rfl⟩
    rw [hk]
    exact Ideal.map_le_iff_le_comap.2 h1
  · rcases (types hF hn S _ ξ).2 (by rw [hk]; exact h1) with h | h
    · rw [hk] at h
      exact absurd h h2
    · exact h
end UpperTheory
