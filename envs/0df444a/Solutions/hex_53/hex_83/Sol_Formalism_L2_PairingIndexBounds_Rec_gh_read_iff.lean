-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Rec.gh_read_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:12:42.457488+00:00
-- url     : https://prove2.me/submissions/8a579d98-8c07-4e45-8222-ff7520f0e174

import Definitions.hex_5b.hex_fd.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_EqOffBound
import Definitions.hex_fc.hex_59.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_AdicBoxOpenness_SqPowMulInvDivPowEqProdPow
import Theorems.hex_14.hex_59.Thm_Formalism_L2_PairingIndexBounds_Rec_gh_hatY_coe
import Theorems.hex_48.hex_d0.Thm_Formalism_L2_PairingIndexBounds_Rec_gh_read_fwd
import Theorems.hex_e4.hex_7b.Thm_Formalism_L2_PairingIndexBounds_Rec_gh_read_bwd
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Rec
open IsDedekindDomain
variable {R : Type} [CommRing R] [IsDedekindDomain R] {K : Type} [Field K] [Algebra R K] [IsFractionRing R K]
  {m n : Type}
variable [Fintype m] [Fintype n]
namespace Formalism.L2.PairingIndexBounds.Rec
theorem _root_.solution (hC : ClosChar) (I : Ideal R) {γ t B : R} (v : HeightOneSpectrum R) (hγ0 : γ ≠ 0)
    (hγI : γ ∈ I) (ht : t ∉ v.asIdeal) (hto : ∀ c ∈ I, ∃ o : R, t * c = γ * o)
    (hcopB : ∀ s : R, s ∉ v.asIdeal → IsCoprime s B) (Y : Submodule R (Matrix m n K)) {d : R} (hd : d ≠ 0)
    (hl : LowB d (Y : Set (Matrix m n K))) {w : Matrix m n K} (hB : B • w ∈ I • Y) :
    w ∈ I • Y ↔ matI v ((algebraMap R K γ)⁻¹ • w) ∈ hatY v Y := by
  rw [← SetLike.mem_coe (x := matI v _), gh_hatY_coe, hC R K v m n Y d hd hl]
  constructor
  · exact gh_read_fwd I v hγ0 ht hto Y
  · rintro ⟨s, hs, h⟩
    exact gh_read_bwd I v hγ0 hγI hcopB Y hB hs h
end Formalism.L2.PairingIndexBounds.Rec
