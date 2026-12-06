-- Prove2me | solution 1 for GlobalTheory.EisRestrict.LatLocPre.prj_mem_L
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:01:53.349492+00:00
-- url     : https://prove2.me/submissions/8892e42e-24be-4177-a3ab-3e806b339802

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_fd.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatticeZeroTorus
import Definitions.hex_fe.hex_8f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsConstAlongSingleton_e9345436ce1f836b
import Definitions.hex_98.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedLocalLatticeMembership
import Theorems.hex_da.hex_12.Thm_GlobalTheory_EisRestrict_LatLocPre_prj_apply
import Theorems.hex_28.hex_a7.Thm_Formalism_HN_PlaceDecomposition_prj_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes GlobalTheory.EisRestrict
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.EisRestrict GlobalTheory.EisRestrict.LatLocPre
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ}
  (J : Matrix (Fin n) (Fin n) E) {r : ℕ} (X Y : Matrix (Fin n) (Fin (r + 1)) E)
variable {σ J X Y}
variable (σ J X Y)
variable {σ J X Y}
namespace GlobalTheory.EisRestrict.LatLocPre
theorem _root_.solution {L : Submodule (𝓞 E) (Fin n → E)} {a : GL (Fin n) (AF F ⊗[F] E)}
    (hA : GlobalTheory.EisLine.IsAdapted σ J X Y L a) {z : Fin n → E} (hz : z ∈ L) : prj σ J X Y z ∈ L := by
  obtain ⟨h1, h2⟩ := hA.split z hz 0
  rw [mulVec_zero_eq] at h1 h2
  rw [prj_apply]
  exact sub_mem (sub_mem hz h1) h2
end GlobalTheory.EisRestrict.LatLocPre
