-- Prove2me | solution 1 for PI.VolSemiDirect.W.Md.isClosed_Wsub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:48:52.37234+00:00
-- url     : https://prove2.me/submissions/b6938529-ced5-48af-b3f5-30280aee8d46

import Mathlib
import Definitions.hex_c1.hex_b1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ModDefs
import Definitions.hex_88.hex_75.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_StabilizerFixesFrameVector
import Definitions.hex_ee.hex_e4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ModOne
import Theorems.hex_25.hex_63.Thm_PI_VolSemiDirect_W_Md_continuous_hermitian_form_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolSemiDirect PI.VolSemiDirect.W PI.VolSemiDirect.W.Md
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory
open scoped TensorProduct
variable {F E : Type} [Field F] [Field E] [Algebra F E] {R : Type} [CommRing R] [Algebra F R]
  [TopologicalSpace R] (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
namespace PI.VolSemiDirect.W.Md
theorem _root_.solution [IsTopologicalRing (R ⊗[F] E)] [T2Space (R ⊗[F] E)] {r : ℕ}
    (P : Frame E M r) : IsClosed (Wsub R σ J P : Set (Fin M → R ⊗[F] E)) := by
  have : (Wsub R σ J P : Set (Fin M → R ⊗[F] E)) =
      ((⋂ a, {w | hR R σ J (ratV (F := F) R (P.e a)) w = 0}) ∩
        (⋂ a, {w | hR R σ J (ratV (F := F) R (P.f a)) w = 0})) ∩
        {w | hR R σ J (ratV (F := F) R P.z) w = 0} := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, SetLike.mem_coe]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
  rw [this]
  exact ((isClosed_iInter fun a => isClosed_eq (continuous_hermitian_form_left σ J _) continuous_const).inter
    (isClosed_iInter fun a => isClosed_eq (continuous_hermitian_form_left σ J _) continuous_const)).inter
    (isClosed_eq (continuous_hermitian_form_left σ J _) continuous_const)
end PI.VolSemiDirect.W.Md
