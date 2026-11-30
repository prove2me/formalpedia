-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Glob.relIndex_normOneLevel_maximalCompact_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:23:37.397955+00:00
-- url     : https://prove2.me/submissions/0a993796-9d42-4485-981a-2721ff39844d

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_c1.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_FormsFin
import Definitions.hex_28.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinSTest
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace UpperTheory.V.Z.Sym.Glob
open NumberField IsDedekindDomain Matrix Loc
section Generic
variable {I G : Type} [Group G] {Gv : I → Type} [∀ v, Group (Gv v)] {K : ∀ v, Subgroup (Gv v)} (P : RPG G Gv K)
private theorem mem_box (U : ∀ v, Subgroup (Gv v)) (g : G) : g ∈ P.box U ↔ ∀ v, P.p v g ∈ U v := by
  simp [RPG.box, Subgroup.mem_iInf]
end Generic
variable {F : Type} [Field F] [NumberField F] {Δ : F}
end UpperTheory.V.Z.Sym.Glob
end

set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Glob
open NumberField IsDedekindDomain Matrix Loc
variable {F : Type} [Field F] [NumberField F] {Δ : F}
namespace UpperTheory.V.Z.Sym.Glob
theorem _root_.solution (D : Dat Δ) (h : D.Ok) : D.U2.relIndex ((rpg _ _).box fun v => KD (cv v Δ) (Ov v)) ≠ 0 := by
  set L := (rpg (fun v => ↥(DX (cv v Δ))) fun v => KD (cv v Δ) (Ov v)).box fun v => KD (cv v Δ) (Ov v) with hL
  set M := ⨅ v : (D.Sg : Set (Pl F)), Subgroup.comap ((rpg (fun v => ↥(DX (cv v Δ))) fun v => KD (cv v Δ) (Ov v)).p v) (D.S v).J2 with hM
  have hsub : L ⊓ M ≤ D.U2 := by
    intro g hg
    rw [Subgroup.mem_inf] at hg
    obtain ⟨hgL, hgM⟩ := hg
    rw [hL, mem_box] at hgL
    rw [hM, Subgroup.mem_iInf] at hgM
    rw [Dat.U2, mem_box]
    intro v
    unfold Dat.J2v
    split_ifs with hv
    · exact hgM ⟨v, hv⟩
    · exact hgL v
  have hMne : M.relIndex L ≠ 0 := by
    rw [hM]
    haveI : Finite (D.Sg : Set (Pl F)) := D.Sg.finite_toSet.to_subtype
    apply Subgroup.relIndex_iInf_ne_zero
    rintro ⟨v, hv⟩
    rw [Subgroup.relIndex_comap]
    have hmap : Subgroup.map ((rpg (fun v => ↥(DX (cv v Δ))) fun v => KD (cv v Δ) (Ov v)).p v) L ≤ KD (cv v Δ) (Ov v) := by
      rw [Subgroup.map_le_iff_le_comap]
      intro g hg
      rw [hL, mem_box] at hg
      exact hg v
    intro h0
    exact (h.sig v hv).levelTwoFiniteIndex (Subgroup.relIndex_eq_zero_of_le_right hmap h0)
  have hinf : (L ⊓ M).relIndex L ≠ 0 :=
    Subgroup.relIndex_inf_ne_zero (by rw [Subgroup.relIndex_self]; exact one_ne_zero) hMne
  intro h0
  exact hinf (Subgroup.relIndex_eq_zero_of_le_left hsub h0)
end UpperTheory.V.Z.Sym.Glob
