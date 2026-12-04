-- Prove2me | solution 1 for Formalism.L2.G.RelativeIndexFlags.loc_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:32:57.718276+00:00
-- url     : https://prove2.me/submissions/cebb96f3-eb05-4d72-855a-302af406ccb6

import Definitions.hex_f7.hex_e0.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_GramInvIntV
import Definitions.hex_6e.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_RestGramW
import Definitions.hex_6e.hex_99.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLcInt
import Definitions.hex_19.hex_a6.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGlob
import Definitions.hex_cb.hex_db.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtOneRec
import Definitions.hex_05.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_SelfDualCongr
import Theorems.hex_89.hex_44.Thm_Formalism_L2_G_RelativeIndexFlags_selfDual_congr
import Theorems.hex_cc.hex_2b.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_val_mul
import Theorems.hex_1a.hex_e8.Thm_Formalism_L2_G_RelativeIndexFlags_latS_dual_eq
import Theorems.hex_69.hex_83.Thm_Formalism_L2_G_RelativeIndexFlags_latS_of_locBasis
import Theorems.hex_91.hex_fb.Thm_Formalism_L2_G_RelativeIndexFlags_selfDual_move
import Theorems.hex_5f.hex_87.Thm_Formalism_L2_G_natCast_notMem
import Theorems.hex_50.hex_a7.Thm_Formalism_L2_G_self_dual_lattice_at
import Theorems.hex_dd.hex_a1.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwG_span_dualSet
import Theorems.hex_82.hex_5e.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rlv_yloc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.RelativeIndexFlags
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG Formalism.L2.G.Cmp
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
  {σ : E →ₐ[F] E} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
namespace Formalism.L2.G.RelativeIndexFlags
theorem _root_.solution (S : StepLevel F E σ J T f bad) (v : HeightOneSpectrum (𝓞 F)) {p : ℕ} (hp : p.Prime)
    (hv : (p : 𝓞 F) ∈ v.asIdeal) (hT : ¬ p ∣ T) (Lc : Submodule (𝓞 E) (Fin n → E))
    (y : UPts σ J (FiniteAdeleRing (𝓞 F) F))
    (hy : ∀ x, x ∈ Formalism.L2.GlobalTheoryTheory.Comp.hat F Lc ↔
      ((y.1⁻¹ : GL (Fin n) _) : Matrix (Fin n) (Fin n) _) *ᵥ x ∈ Formalism.L2.GlobalTheoryTheory.Comp.hat F S.Lb)
    (hle : ∀ x ∈ Lc, x ∈ dualSet (σ : E →+* E) J Lc)
    (B' : GL (Fin n) E) (hB' : IsLocBasis p (dualSet (σ : E →+* E) J Lc) B') :
    SelfDualAt σ J v (latB B') ∧ ∀ (κ : S.U) (x : Fin n → E ⊗[F] v.adicCompletion F),
      x ∈ latS (F := F) (v.adicCompletion F) (intV E v) (latB B') ↔
        (((bc (prV (E := E) v) (y.1 * κ.1))⁻¹ : GL (Fin n) (E ⊗[F] v.adicCompletion F)) :
          Matrix (Fin n) (Fin n) (E ⊗[F] v.adicCompletion F)) *ᵥ x ∈ latS (F := F) (v.adicCompletion F) (intV E v) S.Lb := by
  have hsdb : SelfDualAt σ J v S.Lb := self_dual_lattice_at F E n σ J v S.Lb T S.Lb_fin
    (fun x hx y hy => S.Lb_int y hy x hx) (fun y hy => S.Lb_dual y hy) (natCast_notMem v hp hv hT)
  have hyl : ∀ x, x ∈ latS (F := F) (v.adicCompletion F) (intV E v) Lc ↔
      (((bc (prV (E := E) v) y.1)⁻¹ : GL (Fin n) (E ⊗[F] v.adicCompletion F)) :
        Matrix (Fin n) (Fin n) (E ⊗[F] v.adicCompletion F)) *ᵥ x ∈ latS (F := F) (v.adicCompletion F) (intV E v) S.Lb := by
    intro x
    rw [← map_inv]
    exact Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rlv_yloc v y.1 hy x
  have hsdc : SelfDualAt σ J v Lc := selfDual_move v (bc (prV (E := E) v) y.1) (Formalism.UG.P.afsplit_bc_mem σ J v _ y.2) hyl hsdb
  have hLd : ((dualL (σ : E →+* E) J Lc : Submodule (𝓞 E) (Fin n → E)) : Set (Fin n → E)) = dualSet (σ : E →+* E) J Lc :=
    Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwG_span_dualSet _ _ _
  have e1 := latS_dual_eq v hLd (fun x hx => Submodule.subset_span (hle x hx)) hsdc
  have e2 := latS_of_locBasis v hp hv (dualL (σ : E →+* E) J Lc) B' (by rw [hLd]; exact hB')
  have e : latS (F := F) (v.adicCompletion F) (intV E v) Lc = latS (F := F) (v.adicCompletion F) (intV E v) (latB B') :=
    e1.symm.trans e2
  refine ⟨selfDual_congr v e hsdc, fun κ x => ?_⟩
  have hκ : bc (prV (E := E) v) κ.1 ∈ stabGL (latS (F := F) (v.adicCompletion F) (intV E v) S.Lb) :=
    (S.Uloc_lev v (((S.U_eq κ.1).1 κ.2).2 v)).2
  have hκ' := (stabGL (latS (F := F) (v.adicCompletion F) (intV E v) S.Lb)).inv_mem hκ
  rw [← e, hyl x, map_mul, _root_.mul_inv_rev, Units.val_mul, ← Matrix.mulVec_mulVec]
  exact hκ' _
end Formalism.L2.G.RelativeIndexFlags
