-- Prove2me | solution 1 for UpperTheory.Esk.ImaginaryPartBound.good_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:16:48.143341+00:00
-- url     : https://prove2.me/submissions/9d291241-c608-4ad2-909b-a48a09f4265a

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_f4.hex_07.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ImaginaryPartBoundProof
import Theorems.hex_5b.hex_35.Thm_UpperTheory_Esk_ImaginaryPartBound_fiber_fin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.ImaginaryPartBound
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)
namespace UpperTheory.Esk.ImaginaryPartBound
theorem _root_.solution (hB : B1b) (hC : B1c) (hE : E0d) (hM : Mult) (hD : D.Ax) (C c Cm : ℝ) (hc : 0 < c)
    (S0 : Finset Gf) (a : Gf) : (Prod.fst '' {q | Good D C c Cm (W D S0) a q}).Finite := by
  classical
  have hW : (W D S0).Finite := S0.finite_toSet.image _
  have hTf : ∀ ω, (T D a ω).Finite := by
    intro ω
    refine ((hD.dbl a).image (fun x : Gf ⧸ D.H => (D.rep ω : Gf) • x)).subset ?_
    rintro _ ⟨h, hh, rfl⟩
    refine ⟨((h * a : Gf) : Gf ⧸ D.H), ⟨h, hh, rfl⟩, ?_⟩
    show (D.rep ω : Gf) • ((h * a : Gf) : Gf ⧸ D.H) = ((D.rep ω * h * a : Gf) : Gf ⧸ D.H)
    rw [mul_assoc]
    rfl
  have hK : ((W D S0) ×ˢ ((⋃ ω ∈ W D S0, T D a ω) ×ˢ (Set.univ : Set (I → Bool)))).Finite :=
    hW.prod ((hW.biUnion fun ω _ => hTf ω).prod Set.finite_univ)
  refine (hK.biUnion fun k _ => fiber_fin D hB hC hE hM hD C c Cm hc (W D S0) a k).subset ?_
  rintro _ ⟨q, hq, rfl⟩
  exact Set.mem_biUnion (x := key D q)
    ⟨hq.2.2.1, Set.mem_biUnion hq.2.2.1 hq.2.2.2.2, Set.mem_univ _⟩ ⟨q, ⟨hq, rfl⟩, rfl⟩
end UpperTheory.Esk.ImaginaryPartBound
