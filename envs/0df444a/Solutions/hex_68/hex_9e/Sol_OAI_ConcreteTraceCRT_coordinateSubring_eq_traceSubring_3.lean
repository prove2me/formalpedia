-- Prove2me | solution 3 for OAI.ConcreteTraceCRT.coordinateSubring_eq_traceSubring
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:07:22.31751+00:00
-- url     : https://prove2.me/submissions/283b5d1d-7b0f-40b4-b440-d5ba13c74334

import Definitions.hex_3c.hex_d4.Def_OAI_NumberTheory_DirichletL_ChineseRemainder_AdditiveCharacters
import Definitions.hex_3e.hex_a6.Def_OAI_NumberTheory_DirichletL_GaussSum_FiniteFourier
import Definitions.hex_78.hex_2d.Def_OAI_NumberTheory_DirichletL_GaussSum_ChineseRemainder
import Definitions.hex_47.hex_21.Def_OAI_NumberTheory_DirichletL_Arithmetic_EisensteinEmbedding
set_option autoImplicit false
open OAI
noncomputable section
open scoped BigOperators
open MulChar AddChar
open scoped BigOperators
open Filter Asymptotics MeasureTheory
open scoped Topology
open MeasureTheory Real
open scoped FourierTransform SchwartzMap
open Finset Complex
open scoped Classical
open scoped Classical
open OAI.ConcreteTraceCRT
open EisensteinEmbedding IdealGaussCRT
theorem solution :
    coordinateSubring = ShortDraftTrace.eisensteinSubring := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold coordinateSubring; try unfold ShortDraftTrace.eisensteinSubring; first | rfl | ring | abel | norm_num | simp_all | grind)
