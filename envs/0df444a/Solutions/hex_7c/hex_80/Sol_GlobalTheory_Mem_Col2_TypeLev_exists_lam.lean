-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TypeLev.exists_lam
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:05:47.811571+00:00
-- url     : https://prove2.me/submissions/cd8ef147-534b-43f2-9947-16374482aa46

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_37.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemPrinCongOfSm
import Definitions.hex_18.hex_73.Def_Formalism_LocalToGlobal_Columns_RecLevelLoc
import Definitions.hex_90.hex_de.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_SplitStab
import Definitions.hex_43.hex_8d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitIntLoc
import Definitions.hex_4b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemIdSOfResSEqZero
import Definitions.hex_ce.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPtOfOfDecoRaw
import Theorems.hex_c5.hex_14.Thm_GlobalTheory_Mem_Col2_TypeLev_inJSym_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.UG Formalism.UG.P Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Col2 Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TypeLev
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
variable [StarRing E] {hc : CMData F E} [NeZero n] {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}
variable {κ κ' K : Type} [Field κ] [Field κ'] [Field K] {n k rS t : ℕ} {zl : Bool}
theorem solution (e : κ ≃+* κ') (emb : K →+* ℂ) (l : Lev κ K n) (g : Matrix (Fin n) (Fin n) κ' → ℂ)
    (hH : ∀ M, M ∈ l.H ↔ M ∈ JSymG κ n k rS t zl) (hl : ∀ M : l.H, emb ((l.lam M : Kˣ) : K) = g (M.1.1.map e)) :
    ∃ lam : JSymG κ' n k rS t zl →* ℂˣ, (∀ M, ((lam M : ℂˣ) : ℂ) = g M.1.1) ∧
      (∀ M, M ∈ l.H ↔ bc e.toRingHom M ∈ JSymG κ' n k rS t zl) ∧
      ∀ M hM hM', ((lam ⟨bc e.toRingHom M, hM'⟩ : ℂˣ) : ℂ) = emb ((l.lam ⟨M, hM⟩ : Kˣ) : K) := by
  have h1 : ∀ M, M ∈ l.H ↔ bc e.toRingHom M ∈ JSymG κ' n k rS t zl := fun M =>
    (hH M).trans (and_congr (inJSym_map e.toRingHom _) (inJSym_map e.toRingHom _)).symm
  have h2 : ∀ M : GL (Fin n) κ', bc e.toRingHom (bc e.symm.toRingHom M) = M := fun M =>
    Units.ext (Matrix.ext fun i j => e.apply_symm_apply _)
  let lam : JSymG κ' n k rS t zl →* ℂˣ := (Units.map emb.toMonoidHom).comp (l.lam.comp
    (((bc e.symm.toRingHom).comp (Subgroup.subtype _)).codRestrict l.H fun M => (h1 _).2 ((h2 M.1).symm ▸ M.2)))
  have h3 : ∀ M, ((lam M : ℂˣ) : ℂ) = g M.1.1 := fun M => (hl _).trans (congrArg g (congrArg Units.val (h2 M.1)))
  exact ⟨lam, h3, h1, fun M hM hM' => (h3 _).trans (hl ⟨M, hM⟩).symm⟩
