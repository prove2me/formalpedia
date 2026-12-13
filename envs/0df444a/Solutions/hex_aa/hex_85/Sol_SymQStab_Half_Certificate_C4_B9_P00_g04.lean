-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B9_P00_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:29:22.825257+00:00
-- url     : https://prove2.me/submissions/62f43848-1861-4ca9-b40e-2bdffb45381c

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-
Modified from the Google Research Lean release v1.0.0 for Prove2Me.
Split the upstream replay at complete witness trees. Imports use registered Prove2Me modules.

Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
import Definitions.hex_f0.hex_c6.Def_YuHalf_Cert_Data_C4_B9_Base
import Definitions.hex_c3.hex_6d.Def_YuHalf_Cert_Check4Fast

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast
open YuHalf.Cert.Data

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast

private theorem c4_B9_sub_26_p0 :
    evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8645122 15916538) (.lf 10538816 19374587)) (.spT (.lf 8628303 15872007) (.lf 10518312 19323328))) (.lf 14294888 26288422)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_26_p1 :
    evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩ ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8615658 15837376) (.lf 10502897 19283639)) (.spT (.lf 8598879 15792953) (.lf 10482443 19232505))) (.lf 14260040 26190846)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_26_p2 :
    evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8582101 15750182) (.lf 10461990 19183022)) (.spT (.lf 8565355 15634478) (.lf 10441576 19142195))) (.lf 14232215 26107372)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_26_p3 :
    evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8548642 15591976) (.lf 10421202 19092849)) (.spT (.lf 8540286 15544464) (.lf 10411015 19041915))) (.lf 14204445 26024062)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_26_p4 :
    evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8523622 15512318) (.lf 10390701 19002944)) (.spT (.lf 8506941 15478481) (.lf 10370367 18962276))) (.lf 14176728 25940966)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_26_p5 :
    evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩ ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8449912 15436204) (.lf 10350132 18913202)) (.spT (.lf 8433344 15392286) (.lf 10329838 18862466))) (.lf 14149066 25857981)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_26_p6 :
    evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8416889 15330120) (.lf 10309682 18833801)) (.spT (.lf 8368388 15282925) (.lf 10299554 18783164))) (.lf 14121458 25775157)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_26_p7 :
    evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8360272 15249774) (.lf 10289565 18746618)) (.spT (.lf 8343847 15216214) (.lf 10269350 18706188))) (.lf 14093904 25692494)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_26_p8 :
    evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8319439 15174532) (.lf 10239310 18654297)) (.spT (.lf 8303063 15130991) (.lf 10219154 18603907))) (.lf 14052677 25610089)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_26_p9 :
    evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩ ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8295737 15101950) (.lf 10210138 18571802)) (.spT (.lf 8279551 15048973) (.lf 10190216 18531957))) (.lf 14038954 25541473)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_26_p10 :
    evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8247561 14995493) (.lf 10175304 18493253)) (.spT (.lf 8235473 14960852) (.lf 10160391 18453486))) (.lf 14011560 25459267)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_26_p11 :
    evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8219404 14922910) (.lf 10140566 18408729)) (.spT (.lf 8191575 14886632) (.lf 10130644 18369040))) (.lf 13984221 25390918)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_26_p12 :
    evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8175591 14822303) (.lf 10110876 18337412)) (.spT (.lf 8163580 14782904) (.lf 10096022 18292849))) (.lf 13956934 25315879)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_26_p13 :
    evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩ ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8112267 14715251) (.lf 10081264 18259446)) (.spT (.lf 8096361 14682666) (.lf 10061497 18219911))) (.lf 13929701 25234180)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_26_p14 :
    evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8087934 14650842) (.lf 10051025 18184405)) (.spT (.lf 8072214 14613755) (.lf 10031489 18140451))) (.lf 13916085 25173025)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_26_p15 :
    evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8064323 14580684) (.lf 10021683 18103932)) (.spT (.lf 8048634 14548544) (.lf 10002186 18064937))) (.lf 13888958 25098426)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_26 :
    evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 8645122 15916538) (.lf 10538816 19374587)) (.spT (.lf 8628303 15872007) (.lf 10518312 19323328))) (.lf 14294888 26288422)) (.spT (.spC (.spT (.lf 8615658 15837376) (.lf 10502897 19283639)) (.spT (.lf 8598879 15792953) (.lf 10482443 19232505))) (.lf 14260040 26190846))) (.spC (.spT (.spC (.spT (.lf 8582101 15750182) (.lf 10461990 19183022)) (.spT (.lf 8565355 15634478) (.lf 10441576 19142195))) (.lf 14232215 26107372)) (.spT (.spC (.spT (.lf 8548642 15591976) (.lf 10421202 19092849)) (.spT (.lf 8540286 15544464) (.lf 10411015 19041915))) (.lf 14204445 26024062)))) (.spC (.spC (.spT (.spC (.spT (.lf 8523622 15512318) (.lf 10390701 19002944)) (.spT (.lf 8506941 15478481) (.lf 10370367 18962276))) (.lf 14176728 25940966)) (.spT (.spC (.spT (.lf 8449912 15436204) (.lf 10350132 18913202)) (.spT (.lf 8433344 15392286) (.lf 10329838 18862466))) (.lf 14149066 25857981))) (.spC (.spT (.spC (.spT (.lf 8416889 15330120) (.lf 10309682 18833801)) (.spT (.lf 8368388 15282925) (.lf 10299554 18783164))) (.lf 14121458 25775157)) (.spT (.spC (.spT (.lf 8360272 15249774) (.lf 10289565 18746618)) (.spT (.lf 8343847 15216214) (.lf 10269350 18706188))) (.lf 14093904 25692494))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 8319439 15174532) (.lf 10239310 18654297)) (.spT (.lf 8303063 15130991) (.lf 10219154 18603907))) (.lf 14052677 25610089)) (.spT (.spC (.spT (.lf 8295737 15101950) (.lf 10210138 18571802)) (.spT (.lf 8279551 15048973) (.lf 10190216 18531957))) (.lf 14038954 25541473))) (.spC (.spT (.spC (.spT (.lf 8247561 14995493) (.lf 10175304 18493253)) (.spT (.lf 8235473 14960852) (.lf 10160391 18453486))) (.lf 14011560 25459267)) (.spT (.spC (.spT (.lf 8219404 14922910) (.lf 10140566 18408729)) (.spT (.lf 8191575 14886632) (.lf 10130644 18369040))) (.lf 13984221 25390918)))) (.spC (.spC (.spT (.spC (.spT (.lf 8175591 14822303) (.lf 10110876 18337412)) (.spT (.lf 8163580 14782904) (.lf 10096022 18292849))) (.lf 13956934 25315879)) (.spT (.spC (.spT (.lf 8112267 14715251) (.lf 10081264 18259446)) (.spT (.lf 8096361 14682666) (.lf 10061497 18219911))) (.lf 13929701 25234180))) (.spC (.spT (.spC (.spT (.lf 8087934 14650842) (.lf 10051025 18184405)) (.spT (.lf 8072214 14613755) (.lf 10031489 18140451))) (.lf 13916085 25173025)) (.spT (.spC (.spT (.lf 8064323 14580684) (.lf 10021683 18103932)) (.spT (.lf 8048634 14548544) (.lf 10002186 18064937))) (.lf 13888958 25098426)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩) (by decide +kernel) c4_B9_sub_26_p0 c4_B9_sub_26_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩) (by decide +kernel) c4_B9_sub_26_p2 c4_B9_sub_26_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩) (by decide +kernel) c4_B9_sub_26_p4 c4_B9_sub_26_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩) (by decide +kernel) c4_B9_sub_26_p6 c4_B9_sub_26_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩) (by decide +kernel) c4_B9_sub_26_p8 c4_B9_sub_26_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩) (by decide +kernel) c4_B9_sub_26_p10 c4_B9_sub_26_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩) (by decide +kernel) c4_B9_sub_26_p12 c4_B9_sub_26_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩) (by decide +kernel) c4_B9_sub_26_p14 c4_B9_sub_26_p15))))

private theorem c4_B9_sub_27_p0 :
    evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 30643256 60467010) (.lf 30643256 60467010)) (.spC (.lf 30374979 59513134) (.lf 30374979 59513134))) (.spC (.lf 30051696 58307701) (.lf 30051696 58307701))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_27_p1 :
    evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 29761052 56970282) (.lf 29761052 56970282)) (.spC (.lf 29529449 55928067) (.lf 29529449 55928067))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_27_p2 :
    evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 29417895 55079420) (.lf 29417895 55079420)) (.spC (.lf 29360550 54391282) (.lf 29360550 54391282))) (.spC (.spC (.lf 29331878 53831932) (.lf 29331878 53831932)) (.spC (.lf 29346200 53359299) (.lf 29346200 53359299)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_27 :
    evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 30643256 60467010) (.lf 30643256 60467010)) (.spC (.lf 30374979 59513134) (.lf 30374979 59513134))) (.spC (.lf 30051696 58307701) (.lf 30051696 58307701))) (.spC (.spC (.lf 29761052 56970282) (.lf 29761052 56970282)) (.spC (.lf 29529449 55928067) (.lf 29529449 55928067)))) (.spC (.spC (.spC (.lf 29417895 55079420) (.lf 29417895 55079420)) (.spC (.lf 29360550 54391282) (.lf 29360550 54391282))) (.spC (.spC (.lf 29331878 53831932) (.lf 29331878 53831932)) (.spC (.lf 29346200 53359299) (.lf 29346200 53359299))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩) (by decide +kernel) c4_B9_sub_27_p0 c4_B9_sub_27_p1) c4_B9_sub_27_p2)

private theorem c4_B9_sub_28_p0 :
    evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.lf 50826653 100265045) (.lf 50826653 100265045)) (.spC (.lf 50826653 98875254) (.lf 50826653 98875254))) (.spC (.spC (.lf 50925924 97832037) (.lf 50925924 97832037)) (.spC (.lf 51075267 97035541) (.lf 51075267 97035541)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_28_p1 :
    evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.lf 51372210 96483280) (.lf 51372210 96483280)) (.spC (.lf 51623788 96030440) (.lf 51623788 96030440))) (.spC (.spC (.lf 51977282 95726273) (.lf 51977282 95726273)) (.spC (.lf 52333989 95471482) (.lf 52333989 95471482)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_28 :
    evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 50826653 100265045) (.lf 50826653 100265045)) (.spC (.lf 50826653 98875254) (.lf 50826653 98875254))) (.spC (.spC (.lf 50925924 97832037) (.lf 50925924 97832037)) (.spC (.lf 51075267 97035541) (.lf 51075267 97035541)))) (.spC (.spC (.spC (.lf 51372210 96483280) (.lf 51372210 96483280)) (.spC (.lf 51623788 96030440) (.lf 51623788 96030440))) (.spC (.spC (.lf 51977282 95726273) (.lf 51977282 95726273)) (.spC (.lf 52333989 95471482) (.lf 52333989 95471482))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) c4_B9_sub_28_p0 c4_B9_sub_28_p1)

private theorem c4_B9_sub_29_p0 :
    evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.lf 91244007 181235667) (.lf 91244007 181235667)) (.spC (.lf 92140314 180428991) (.lf 92140314 180428991))) (.spC (.spC (.lf 93043692 179882368) (.lf 93043692 179882368)) (.spC (.lf 94049076 179699571) (.lf 94049076 179699571)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_29_p1 :
    evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.lf 95060988 179641845) (.lf 95060988 179641845)) (.spC (.lf 96088169 179688535) (.lf 96088169 179688535))) (.spC (.spC (.lf 97123455 179876953) (.lf 97123455 179876953)) (.spC (.lf 98172923 180163171) (.lf 98172923 180163171)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_29 :
    evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 91244007 181235667) (.lf 91244007 181235667)) (.spC (.lf 92140314 180428991) (.lf 92140314 180428991))) (.spC (.spC (.lf 93043692 179882368) (.lf 93043692 179882368)) (.spC (.lf 94049076 179699571) (.lf 94049076 179699571)))) (.spC (.spC (.spC (.lf 95060988 179641845) (.lf 95060988 179641845)) (.spC (.lf 96088169 179688535) (.lf 96088169 179688535))) (.spC (.spC (.lf 97123455 179876953) (.lf 97123455 179876953)) (.spC (.lf 98172923 180163171) (.lf 98172923 180163171))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) c4_B9_sub_29_p0 c4_B9_sub_29_p1)

private theorem c4_B9_sub_30_p0 :
    evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 144715789 289956008) (.lf 171515009 344894409)) (.spT (.lf 146852341 290078003) (.lf 174047219 345147630))) (.spC (.spT (.lf 149021643 290463883) (.lf 176618244 345657084)) (.spT (.lf 151073072 290398758) (.lf 179049567 346351748)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_30_p1 :
    evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 152595352 291502964) (.lf 181694930 347572884)) (.spT (.lf 155262825 292398164) (.lf 184015199 348465295))) (.spC (.spT (.lf 157251565 292949882) (.lf 186372225 349735170)) (.spT (.lf 159259689 293323187) (.lf 188752224 350833631)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_30 :
    evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 144715789 289956008) (.lf 171515009 344894409)) (.spT (.lf 146852341 290078003) (.lf 174047219 345147630))) (.spC (.spT (.lf 149021643 290463883) (.lf 176618244 345657084)) (.spT (.lf 151073072 290398758) (.lf 179049567 346351748)))) (.spC (.spC (.spT (.lf 152595352 291502964) (.lf 181694930 347572884)) (.spT (.lf 155262825 292398164) (.lf 184015199 348465295))) (.spC (.spT (.lf 157251565 292949882) (.lf 186372225 349735170)) (.spT (.lf 159259689 293323187) (.lf 188752224 350833631))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) c4_B9_sub_30_p0 c4_B9_sub_30_p1)

theorem c4_B9_sub_31 :
    evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 278740764 566042803) (.lf 331895980 678835577)) (.spT (.lf 288152071 569858824) (.lf 343102001 683779410))) (.spC (.spT (.lf 298425974 576447247) (.lf 353690043 689738589)) (.spT (.lf 304152097 578797338) (.lf 363845500 695341600)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_32 :
    evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 546433407 1137151417) (.lf 647624779 1367361788)) (.spT (.lf 581758395 1156592426) (.lf 689491431 1390911780))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_33 :
    evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1065271295 2304899494) (.lf 1065271295 2304899494)) (.lf 1250960786 2764236658)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_bot_s0_4 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 32)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 32)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 8645122 15916538) (.lf 10538816 19374587)) (.spT (.lf 8628303 15872007) (.lf 10518312 19323328))) (.lf 14294888 26288422)) (.spT (.spC (.spT (.lf 8615658 15837376) (.lf 10502897 19283639)) (.spT (.lf 8598879 15792953) (.lf 10482443 19232505))) (.lf 14260040 26190846))) (.spC (.spT (.spC (.spT (.lf 8582101 15750182) (.lf 10461990 19183022)) (.spT (.lf 8565355 15634478) (.lf 10441576 19142195))) (.lf 14232215 26107372)) (.spT (.spC (.spT (.lf 8548642 15591976) (.lf 10421202 19092849)) (.spT (.lf 8540286 15544464) (.lf 10411015 19041915))) (.lf 14204445 26024062)))) (.spC (.spC (.spT (.spC (.spT (.lf 8523622 15512318) (.lf 10390701 19002944)) (.spT (.lf 8506941 15478481) (.lf 10370367 18962276))) (.lf 14176728 25940966)) (.spT (.spC (.spT (.lf 8449912 15436204) (.lf 10350132 18913202)) (.spT (.lf 8433344 15392286) (.lf 10329838 18862466))) (.lf 14149066 25857981))) (.spC (.spT (.spC (.spT (.lf 8416889 15330120) (.lf 10309682 18833801)) (.spT (.lf 8368388 15282925) (.lf 10299554 18783164))) (.lf 14121458 25775157)) (.spT (.spC (.spT (.lf 8360272 15249774) (.lf 10289565 18746618)) (.spT (.lf 8343847 15216214) (.lf 10269350 18706188))) (.lf 14093904 25692494))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 8319439 15174532) (.lf 10239310 18654297)) (.spT (.lf 8303063 15130991) (.lf 10219154 18603907))) (.lf 14052677 25610089)) (.spT (.spC (.spT (.lf 8295737 15101950) (.lf 10210138 18571802)) (.spT (.lf 8279551 15048973) (.lf 10190216 18531957))) (.lf 14038954 25541473))) (.spC (.spT (.spC (.spT (.lf 8247561 14995493) (.lf 10175304 18493253)) (.spT (.lf 8235473 14960852) (.lf 10160391 18453486))) (.lf 14011560 25459267)) (.spT (.spC (.spT (.lf 8219404 14922910) (.lf 10140566 18408729)) (.spT (.lf 8191575 14886632) (.lf 10130644 18369040))) (.lf 13984221 25390918)))) (.spC (.spC (.spT (.spC (.spT (.lf 8175591 14822303) (.lf 10110876 18337412)) (.spT (.lf 8163580 14782904) (.lf 10096022 18292849))) (.lf 13956934 25315879)) (.spT (.spC (.spT (.lf 8112267 14715251) (.lf 10081264 18259446)) (.spT (.lf 8096361 14682666) (.lf 10061497 18219911))) (.lf 13929701 25234180))) (.spC (.spT (.spC (.spT (.lf 8087934 14650842) (.lf 10051025 18184405)) (.spT (.lf 8072214 14613755) (.lf 10031489 18140451))) (.lf 13916085 25173025)) (.spT (.spC (.spT (.lf 8064323 14580684) (.lf 10021683 18103932)) (.spT (.lf 8048634 14548544) (.lf 10002186 18064937))) (.lf 13888958 25098426)))))) = true) ∧
    (evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 30643256 60467010) (.lf 30643256 60467010)) (.spC (.lf 30374979 59513134) (.lf 30374979 59513134))) (.spC (.lf 30051696 58307701) (.lf 30051696 58307701))) (.spC (.spC (.lf 29761052 56970282) (.lf 29761052 56970282)) (.spC (.lf 29529449 55928067) (.lf 29529449 55928067)))) (.spC (.spC (.spC (.lf 29417895 55079420) (.lf 29417895 55079420)) (.spC (.lf 29360550 54391282) (.lf 29360550 54391282))) (.spC (.spC (.lf 29331878 53831932) (.lf 29331878 53831932)) (.spC (.lf 29346200 53359299) (.lf 29346200 53359299))))) = true) ∧
    (evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 50826653 100265045) (.lf 50826653 100265045)) (.spC (.lf 50826653 98875254) (.lf 50826653 98875254))) (.spC (.spC (.lf 50925924 97832037) (.lf 50925924 97832037)) (.spC (.lf 51075267 97035541) (.lf 51075267 97035541)))) (.spC (.spC (.spC (.lf 51372210 96483280) (.lf 51372210 96483280)) (.spC (.lf 51623788 96030440) (.lf 51623788 96030440))) (.spC (.spC (.lf 51977282 95726273) (.lf 51977282 95726273)) (.spC (.lf 52333989 95471482) (.lf 52333989 95471482))))) = true) ∧
    (evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 91244007 181235667) (.lf 91244007 181235667)) (.spC (.lf 92140314 180428991) (.lf 92140314 180428991))) (.spC (.spC (.lf 93043692 179882368) (.lf 93043692 179882368)) (.spC (.lf 94049076 179699571) (.lf 94049076 179699571)))) (.spC (.spC (.spC (.lf 95060988 179641845) (.lf 95060988 179641845)) (.spC (.lf 96088169 179688535) (.lf 96088169 179688535))) (.spC (.spC (.lf 97123455 179876953) (.lf 97123455 179876953)) (.spC (.lf 98172923 180163171) (.lf 98172923 180163171))))) = true) ∧
    (evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 144715789 289956008) (.lf 171515009 344894409)) (.spT (.lf 146852341 290078003) (.lf 174047219 345147630))) (.spC (.spT (.lf 149021643 290463883) (.lf 176618244 345657084)) (.spT (.lf 151073072 290398758) (.lf 179049567 346351748)))) (.spC (.spC (.spT (.lf 152595352 291502964) (.lf 181694930 347572884)) (.spT (.lf 155262825 292398164) (.lf 184015199 348465295))) (.spC (.spT (.lf 157251565 292949882) (.lf 186372225 349735170)) (.spT (.lf 159259689 293323187) (.lf 188752224 350833631))))) = true) ∧
    (evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 278740764 566042803) (.lf 331895980 678835577)) (.spT (.lf 288152071 569858824) (.lf 343102001 683779410))) (.spC (.spT (.lf 298425974 576447247) (.lf 353690043 689738589)) (.spT (.lf 304152097 578797338) (.lf 363845500 695341600)))) = true) ∧
    (evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 546433407 1137151417) (.lf 647624779 1367361788)) (.spT (.lf 581758395 1156592426) (.lf 689491431 1390911780))) = true) ∧
    (evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1065271295 2304899494) (.lf 1065271295 2304899494)) (.lf 1250960786 2764236658)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 32)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 32)) (B.zero)))) = true) :=
  ⟨c4_B9_sub_26, c4_B9_sub_27, c4_B9_sub_28, c4_B9_sub_29, c4_B9_sub_30, c4_B9_sub_31, c4_B9_sub_32, c4_B9_sub_33, c4_B9_bot_s0_4⟩
