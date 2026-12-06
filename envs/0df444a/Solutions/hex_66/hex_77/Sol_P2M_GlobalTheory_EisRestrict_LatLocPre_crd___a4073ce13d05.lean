-- Prove2me | solution 1 for P2M_GlobalTheory_EisRestrict_LatLocPre_crd___a4073ce13d05
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:04:34.055136+00:00
-- url     : https://prove2.me/submissions/3eae804d-b491-4a02-8d44-5c2f5f9fe0ec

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
import Theorems.hex_03.hex_78.Thm_GlobalTheory_EisRestrict_LatLocPre_prj_of_mem
import Theorems.hex_42.hex_0d.Thm_P2M_GlobalTheory_EisRestrict_LatLocPre___crd_5a58e07d816f
import Theorems.hex_0a.hex_35.Thm_Formalism_HN_PlaceDecomposition_prj_of_mem
import Theorems.hex_5e.hex_4b.Thm_P2M_GlobalTheory_EisRestrict___injective_acd7a5853a51
import Theorems.hex_5a.hex_c7.Thm_P2M_GlobalTheory_EisRestrict___mem_4c46e7776b57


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
theorem _root_.solution (h : IsCMExt F E σ) (hJ : IsHermND σ J) (hW : IsWittFrame σ J X Y) (u : Fin (dim σ J X Y) → E) :
    crd σ J X Y h hJ hW (ι σ J X Y u) = u :=
  ι_injective σ J X Y (by rw [ι_crd, prj_of_mem σ J X Y (ι_mem σ J X Y u)])
end GlobalTheory.EisRestrict.LatLocPre
