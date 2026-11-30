-- Prove2me | solution 1 for GlobalTheory.Proof.EqOneOfMembership.eq_one_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:07:17.391174+00:00
-- url     : https://prove2.me/submissions/b9c80fda-d42c-4212-abee-913105ab423e

import Mathlib
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_ce.hex_3f.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_TrivialColumnStabiliser
import Definitions.hex_21.hex_77.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EqOneOfMembership
import Theorems.hex_30.hex_76.Thm_GlobalTheory_Proof_EqOneOfMembership_bc_injective
import Theorems.hex_88.hex_5f.Thm_GlobalTheory_Proof_EqOneOfMembership_bc_bc
import Theorems.hex_4c.hex_92.Thm_GlobalTheory_Proof_EqOneOfMembership_iwU_pow_eq_one
import Theorems.hex_9f.hex_37.Thm_GlobalTheory_Proof_EqOneOfMembership_eq_one_of_pow_prime_pow
import Theorems.hex_69.hex_f0.Thm_GlobalTheory_Proof_EqOneOfMembership_isOfFinOrder_of_mem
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
theorem _root_.solution (L : ColLevel R F E sp gp C A clsLat) (i : Fin 2) (hg : (gp i).Prime)
    (hi : Module.finrank ℚ E * R.k < gp i - 1)
    {v : HeightOneSpectrum (𝓞 F)} (hv : (gp i : 𝓞 F) ∈ v.asIdeal)
    {y : GL (Fin R.k) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)}
    (hy : y ∈ UPts sp.cm.sig sp.gram0 (FiniteAdeleRing (𝓞 F) F))
    {γ : GL (Fin R.k) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)}
    (hγ1 : γ ∈ ratPts sp.cm.sig sp.gram0 (FiniteAdeleRing (𝓞 F) F))
    (hU : y⁻¹ * γ * y ∈ L.U) : γ = 1 := by
  have hfin := isOfFinOrder_of_mem L hy hγ1 hU
  obtain ⟨δ, hδ, rfl⟩ := hγ1
  have hloc := ((L.U_eq _).1 hU).2 v
  have hiw := (L.Uloc_g i v hv _ (L.Uloc_le v hloc)).1 hloc
  rw [bc_bc] at hiw
  generalize ((RingHom.fst _ _).comp (L.splitG i v hv).toRingHom).comp
    (prV (E := E) v) = ψ at hiw
  generalize L.frG i v hv = w at hiw
  rw [map_mul, map_mul, map_inv, bc_bc] at hiw
  have hfin1 := (bc ψ).isOfFinOrder hfin
  rw [bc_bc] at hfin1
  generalize ψ.comp (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) = j at hiw hfin1
  generalize bc ψ y = t at hiw
  let Φ : GL (Fin R.k) E →* GL (Fin R.k) (v.adicCompletion F) :=
    (MulAut.conj (t * w)⁻¹).toMonoidHom.comp (bc j)
  have hΦinj : Function.Injective Φ :=
    (MulAut.conj (t * w)⁻¹).injective.comp (bc_injective j.injective)
  have hmem : Φ δ ∈ iwU F R.k v := by
    convert hiw using 1
    change (t * w)⁻¹ * bc j δ * (t * w)⁻¹⁻¹ = _
    group
  have hfin' : IsOfFinOrder (Φ δ) := (MulAut.conj (t * w)⁻¹).toMonoidHom.isOfFinOrder hfin1
  obtain ⟨a, ha⟩ := iwU_pow_eq_one hg hv hmem hfin'
  have h1 : δ ^ gp i ^ a = 1 := hΦinj (by rw [map_pow, ha, map_one])
  rw [eq_one_of_pow_prime_pow hg hi a δ h1, map_one]
end GlobalTheory.Proof.EqOneOfMembership
