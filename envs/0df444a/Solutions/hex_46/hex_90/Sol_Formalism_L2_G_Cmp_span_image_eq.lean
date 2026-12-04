-- Prove2me | solution 1 for Formalism.L2.G.Cmp.span_image_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:35:14.461151+00:00
-- url     : https://prove2.me/submissions/6f9d1f82-6779-4310-a39e-0eee14332ee2

import Definitions.hex_74.hex_cb.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ChainFirstChainKMem
import Definitions.hex_36.hex_73.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanRec
import Definitions.hex_42.hex_23.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_SpanImageEq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.MainNotions.G Formalism.BasicNotions NumberField
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  (P : Places p O Kf) (α : Type) {LL : Type} [Field LL] (e : LL →+* Kf) (Mi : Submodule O (FnP P α))
namespace Formalism.L2.G.Cmp
theorem _root_.solution {V : Type} [AddCommGroup V] [Module LL V] (A : Subring LL)
    (hA : ∀ a ∈ A, e a ∈ Set.range (algebraMap O Kf)) (phi : V ≃ₗ[LL] FormsLL P α e Mi) (S : Set V)
    (hlat : ∀ x, (phi x).1 ∈ Mi ↔ x ∈ Submodule.span A S) (hd : MRatSpan P α e Mi) :
    Submodule.span O ((fun x => (phi x).1) '' S) = Mi := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact (hlat x).2 (Submodule.subset_span hx)
  · refine hd.symm.le.trans ?_
    rw [Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, rfl⟩ := phi.surjective y
    have hx : x ∈ Submodule.span A S := (hlat x).1 hy
    show (phi x).1 ∈ _
    clear hy
    induction hx using Submodule.span_induction with
    | mem z hz => exact Submodule.subset_span ⟨z, hz, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add y z _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
    | smul a y _ h1 =>
      obtain ⟨o, ho⟩ := hA a.1 a.2
      have : (phi (a • y)).1 = o • (phi y).1 := by
        rw [Subring.smul_def, map_smul]
        show e a.1 • (phi y).1 = _
        rw [← ho, algebraMap_smul]
      rw [this]
      exact Submodule.smul_mem _ _ h1
end Formalism.L2.G.Cmp
