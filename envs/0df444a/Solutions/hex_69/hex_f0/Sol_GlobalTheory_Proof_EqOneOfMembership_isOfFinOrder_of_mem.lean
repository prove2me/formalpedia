-- Prove2me | solution 1 for GlobalTheory.Proof.EqOneOfMembership.isOfFinOrder_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:30:26.385436+00:00
-- url     : https://prove2.me/submissions/655702ab-544e-49d0-b4eb-2fb780d622c0

import Mathlib
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_ce.hex_3f.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_TrivialColumnStabiliser
import Definitions.hex_21.hex_77.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EqOneOfMembership
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.EqOneOfMembership
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.UG Formalism.MainNotions.StandardLattice GlobalTheory.IndefiniteRowSideFullHecke.TrivialColumnStabiliser
open scoped TensorProduct
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E] {sp : Spaces R F E} {gp : Fin 2 → ℕ}
    {ι : Type} [Fintype ι] {hc : ι → HCParam R} {C : ColumnChain R ι hc} {A : ColumnsAtT R C}
    {clsLat : ∀ i, C.cls i → Submodule (𝓞 E) (sp.X i).V}
namespace GlobalTheory.Proof.EqOneOfMembership
theorem _root_.solution (L : ColLevel R F E sp gp C A clsLat)
    {y : GL (Fin R.k) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)}
    (hy : y ∈ UPts sp.cm.sig sp.gram0 (FiniteAdeleRing (𝓞 F) F))
    {γ : GL (Fin R.k) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)}
    (hγ1 : γ ∈ ratPts sp.cm.sig sp.gram0 (FiniteAdeleRing (𝓞 F) F))
    (hγ2 : y⁻¹ * γ * y ∈ L.U) : IsOfFinOrder γ := by
  obtain ⟨c, hc⟩ := L.y_bij.2 (Quotient.mk'' ⟨y, hy⟩)
  obtain ⟨a, ha, b, hb, hab⟩ := (DoubleCoset.eq _ _ _ _).1 hc
  have hab' : y = a.1 * (L.y c).1 * b.1 := congrArg Subtype.val hab
  have ha' : a.1 ∈ ratPts sp.cm.sig sp.gram0 (FiniteAdeleRing (𝓞 F) F) := ha
  have hb' : b.1 ∈ L.U := hb
  have h2 : a.1⁻¹ * γ * a.1 ∈ L.U.map (MulAut.conj (L.y c).1).toMonoidHom := by
    refine ⟨_, mul_mem (mul_mem hb' hγ2) (inv_mem hb'), ?_⟩
    rw [hab', MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    group
  obtain ⟨δ, hδ, hδe⟩ := mul_mem (mul_mem (inv_mem ha') hγ1) ha'
  rw [← hδe] at h2
  obtain ⟨s, hs⟩ := (L.stabI_range c δ hδ).2 h2
  have h4 : IsOfFinOrder δ := by
    have := (Subgroup.subtype _).isOfFinOrder ((L.stabI c).isOfFinOrder
      (isOfFinOrder_of_finite s))
    rw [hs] at this
    exact this
  have h5 := (MulAut.conj a.1).toMonoidHom.isOfFinOrder
    ((bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F))).isOfFinOrder h4)
  rw [hδe, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at h5
  convert h5 using 1
  group
end GlobalTheory.Proof.EqOneOfMembership
