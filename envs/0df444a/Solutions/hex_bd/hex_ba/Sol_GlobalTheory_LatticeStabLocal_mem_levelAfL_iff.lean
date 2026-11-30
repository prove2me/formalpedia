-- Prove2me | solution 1 for GlobalTheory.LatticeStabLocal.mem_levelAfL_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:41:21.012333+00:00
-- url     : https://prove2.me/submissions/61e37650-d786-4b96-8b21-486fc33d6037

import Mathlib
import Definitions.hex_62.hex_ff.Def_Formalism_LocalRingCardinality_DataLevel
import Definitions.hex_5b.hex_8a.Def_Formalism_LocalRingCardinality_DataLevelD
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Definitions.hex_4e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemStabGLAdeleIff
import Theorems.hex_d2.hex_4f.Thm_GlobalTheory_LatticeStabLocal_mem_stabGL_adele_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.MainNotions.StandardLattice
open scoped TensorProduct
open GlobalTheory GlobalTheory.LatticeStabLocal
namespace GlobalTheory.LatticeStabLocal
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (N : Submodule (𝓞 E) (Fin n → E)), Module.Finite (𝓞 E) N → ∀ g, g ∈ levelAfL σ J N ↔ g ∈ UPts σ J (FiniteAdeleRing (𝓞 F) F) ∧ ∀ v : HeightOneSpectrum (𝓞 F), bc (prV (E := E) v) g ∈ levelVL σ J v N := by
  intro F E _ _ _ _ _ σ n J N hN g
  constructor
  · intro hg
    obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hg
    exact ⟨h1, fun v => Subgroup.mem_inf.2 ⟨Formalism.UG.P.afsplit_bc_mem σ J v g h1,
      (mem_stabGL_adele_iff N g).1 h2 v⟩⟩
  · rintro ⟨h1, h2⟩
    exact Subgroup.mem_inf.2 ⟨h1, (mem_stabGL_adele_iff N g).2 fun v => (Subgroup.mem_inf.1 (h2 v)).2⟩
end GlobalTheory.LatticeStabLocal
