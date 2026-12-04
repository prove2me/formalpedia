-- Prove2me | solution 1 for Formalism.L2.G.Cmp.first_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:28:25.333663+00:00
-- url     : https://prove2.me/submissions/186e4c42-60da-492f-b614-73d4b139cd2a

import Definitions.hex_7f.hex_4a.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CastGLSymmApply
import Definitions.hex_ef.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsHypA
import Definitions.hex_8d.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsHyp
import Theorems.hex_b6.hex_4b.Thm_Formalism_L2_G_Cmp_fst_mulVec
import Theorems.hex_a6.hex_47.Thm_Formalism_L2_G_Cmp_int_conj_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG Formalism.MainNotions.G
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E] {sp : Spaces R F E} {gp : Fin 2 → ℕ}
    {ι' : Type} [Fintype ι'] {hc : ι' → HCParam R} {C : ColumnChain R ι' hc} {A : ColumnsAtT R C}
    {clsLat : ∀ i, C.cls i → Submodule (𝓞 E) (sp.X i).V}
    {L : ColLevel R F E sp gp C A clsLat} {p nV : ℕ} {W Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq]
namespace Formalism.L2.G.Cmp
theorem _root_.solution (I : LocId L p nV W Qq) (v : Fin nV) (x : GL (Fin R.k) (E ⊗[F] (I.plc v).adicCompletion F)) :
    (∀ y ∈ Formalism.L2.Herm.locL (I.plc v) L.Lb, ∃ y' ∈ Formalism.L2.Herm.locL (I.plc v) L.Lb,
      ∀ a, (splV I v (y' a)).1 = (splV I v (((x : Matrix (Fin R.k) (Fin R.k) _) *ᵥ y) a)).1) ↔
      ∀ a b, (((frV I v)⁻¹ * bc (fstV I v) x * frV I v : GL (Fin R.k) _) : Matrix (Fin R.k) (Fin R.k) _) a b ∈
        (I.plc v).adicCompletionIntegers F := by
  have hfr := I.fr_lat (I.plc v) (I.pl v).2
  refine Iff.trans ?_ (int_conj_iff ((I.plc v).adicCompletionIntegers F).toSubring (frV I v) (bc (fstV I v) x))
  constructor
  · intro h t ht
    obtain ⟨y, hy, e⟩ := (hfr t).2 ht
    obtain ⟨y', hy', e'⟩ := h y hy
    refine (hfr _).1 ⟨y', hy', fun a => ?_⟩
    rw [e' a, fst_mulVec]
    congr 2
    funext b
    exact e b
  · intro h y hy
    have h1 := h (fun b => (splV I v (y b)).1) ((hfr _).1 ⟨y, hy, fun _ => rfl⟩)
    obtain ⟨y', hy', e'⟩ := (hfr _).2 h1
    exact ⟨y', hy', fun a => by rw [e' a, fst_mulVec]⟩
end Formalism.L2.G.Cmp
