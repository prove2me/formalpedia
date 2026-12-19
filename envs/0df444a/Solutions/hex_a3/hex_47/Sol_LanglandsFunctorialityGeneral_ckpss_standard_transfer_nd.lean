-- Prove2me | solution 1 for LanglandsFunctorialityGeneral.ckpss_standard_transfer_nd
-- status  : ACCEPTED   (disprove)
-- author  : @Brian Carpenter
-- created : 2026-12-19T05:59:19.645864+00:00
-- url     : https://prove2.me/submissions/71c6eb7f-330a-4568-82c6-f9c34cd15efe

import Definitions.hex_9a.hex_bf.Def_GlobalLanglandsSetup

set_option autoImplicit false
open LanglandsFunctorialityGeneral

-- Each target representation realizes the required parameter at exactly one place.
private def model : GlobalLanglandsSetup ℕ ℤˣ ℤˣ where
  BaseField := ℚ
  SourceGroup := ℤˣ
  TargetGroup := ℤˣ
  baseFieldIsGlobal := True
  sourceIsConnectedReductive := True
  targetIsConnectedReductive := True
  targetIsQuasiSplit := True
  lHomSatisfiesLanglandsConditions := True
  SourceRep := Unit
  TargetRep := ℕ
  sourceIsAutomorphic := fun _ => True
  targetIsAutomorphic := fun _ => True
  lHom := MonoidHom.id _
  sourceParameter := fun _ _ => 1
  targetParameter := fun i v => if v = i then 1 else -1
  sourceRamified := fun _ => ∅
  targetRamified := fun _ => ∅
  baseFieldIsNumberField := True
  sourceIsSplitClassical := True
  sourceIsGloballyGeneric := fun _ => True
  sourceIsCuspidal := fun _ => True
  targetIsStandardGeneralLinearGroup := True
  standardDualEmbedding := True

private theorem noTransfer (i : ℕ) : ¬ IsWeakTransfer model () i := by
  intro h
  obtain ⟨g, hg⟩ := h (i+1) (by simp [model]) (by simp [model])
  simp [model] at hg

theorem solution : ¬ (∀
    {Place SourceLGroup TargetLGroup : Type}
    [Group SourceLGroup] [Group TargetLGroup]
    (D : GlobalLanglandsSetup Place SourceLGroup TargetLGroup)
    (_hK : D.baseFieldIsGlobal)
    (_hNumberField : D.baseFieldIsNumberField)
    (_hH : D.sourceIsConnectedReductive)
    (_hG : D.targetIsConnectedReductive)
    (_hQuasiSplit : D.targetIsQuasiSplit)
    (_hLHom : D.lHomSatisfiesLanglandsConditions)
    (_hClassical : D.sourceIsSplitClassical)
    (_hStandardTarget : D.targetIsStandardGeneralLinearGroup)
    (_hStandardEmbedding : D.standardDualEmbedding)
    (π : D.SourceRep)
    (_hND : ∃ Pi0 : D.TargetRep, D.targetIsAutomorphic Pi0)
    (_hLocal : ∀ v : Place, v ∉ D.sourceRamified π →
      ∃ Pi' : D.TargetRep, D.targetIsAutomorphic Pi' ∧ v ∉ D.targetRamified Pi' ∧
        ∃ g : TargetLGroup,
          D.targetParameter Pi' v = g * D.lHom (D.sourceParameter π v) * g⁻¹)
    (_hπ : D.sourceIsAutomorphic π)
    (_hCuspidal : D.sourceIsCuspidal π)
    (_hGeneric : D.sourceIsGloballyGeneric π),
    ∃ Pi : D.TargetRep,
      D.targetIsAutomorphic Pi ∧ IsWeakTransfer D π Pi) := by
  intro claim
  have localMatch : ∀ v : ℕ, v ∉ model.sourceRamified () →
      ∃ i : model.TargetRep, model.targetIsAutomorphic i ∧ v ∉ model.targetRamified i ∧
        ∃ g : ℤˣ, model.targetParameter i v = g * model.lHom (model.sourceParameter () v) * g⁻¹ := by
    intro v _
    exact ⟨v, trivial, by simp [model], 1, by simp [model]⟩
  obtain ⟨i, -, hi⟩ := claim model
    trivial trivial trivial trivial trivial trivial trivial trivial trivial ()
    ⟨(0 : ℕ), trivial⟩ localMatch trivial trivial trivial
  exact noTransfer i hi
